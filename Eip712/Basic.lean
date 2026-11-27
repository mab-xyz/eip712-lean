import Contracts.ProofKit.Memory

/-!
# EIP-712: defs, values and the encoding

The definitions follow https://eips.ethereum.org/EIPS/eip-712 ("Specification"), section by
section. Where the text is silent, the choice is the one eth-account and viem make, and the
conformance vectors (`Eip712/Vectors.lean`) check it against both:

- "sorted by name" is `String` order (by code point), which is JavaScript's default `sort` on the
  identifiers `Valid` allows;
- `T[n]` and `T[]` encode the same way: `keccak256` of the concatenated element encodings, with
  no length;
- a struct element of an array encodes as its `hashStruct`, as any struct member does;
- `bytes32` is encoded as is (the padding rule names `bytes1` to `bytes31`).
-/

namespace Eip712

open Contracts.ProofKit

/-- Keccak-256 of a byte string, as a word: Verity's `keccakBytes`. -/
abbrev keccak (bytes : List UInt8) : Nat := keccakBytes bytes

/-- One 32-byte big-endian word. -/
abbrev word (x : Nat) : List UInt8 := toBE 32 x

/-- The UTF-8 bytes of a string. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- A member type: atomic (`uintN`, `intN`, `bool`, `address`, `bytesN`), dynamic (`bytes`,
`string`) or reference (a struct by name, an array `T[n]` or `T[]`). -/
inductive Ty where
  | uint (bits : Nat)
  | int (bits : Nat)
  | bool
  | address
  | fixedBytes (size : Nat)
  | bytes
  | string
  | struct (name : String)
  | array (elem : Ty) (len : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A member variable: its type and its name. -/
structure Member where
  type : Ty
  name : String
  deriving DecidableEq, Repr

/-- A struct type: a name and zero or more members. -/
structure StructDef where
  name : String
  members : List Member
  deriving DecidableEq, Repr

/-- The struct defs in scope. -/
abbrev Types := List StructDef

/-- The members of the struct type named `n`, if one is in scope. -/
def Types.members (defs : Types) (n : String) : List Member :=
  match defs.find? (·.name == n) with
  | some d => d.members
  | none => []

/-- A value. `HasType` says which values a type admits. -/
inductive Val where
  | uint (v : Nat)
  | int (v : Int)
  | bool (b : Bool)
  | address (a : Nat)
  | fixedBytes (b : List UInt8)
  | bytes (b : List UInt8)
  | string (s : String)
  | struct (fields : List Val)
  | array (elems : List Val)
  deriving Repr, Inhabited

/-! ## encodeType -/

/-- The type as written in `encodeType`: `uint256`, `bytes32`, `Person`, `Person[]`, `uint8[3]`. -/
def Ty.name : Ty → String
  | .uint n => "uint" ++ toString n
  | .int n => "int" ++ toString n
  | .bool => "bool"
  | .address => "address"
  | .fixedBytes n => "bytes" ++ toString n
  | .bytes => "bytes"
  | .string => "string"
  | .struct s => s
  | .array t none => t.name ++ "[]"
  | .array t (some n) => t.name ++ "[" ++ toString n ++ "]"

/-- The struct names a member type refers to (through arrays). -/
def Ty.refs : Ty → List String
  | .struct s => [s]
  | .array t _ => t.refs
  | _ => []

/-- One struct type: `name ‖ "(" ‖ member₁ ‖ "," ‖ … ‖ memberₙ ‖ ")"`, each member
`type ‖ " " ‖ name`. -/
def encodeStruct (n : String) (ms : List Member) : String :=
  n ++ "(" ++ ",".intercalate (ms.map fun m => m.type.name ++ " " ++ m.name) ++ ")"

/-- The struct names that the members of `n` refer to directly. -/
def directRefs (defs : Types) (n : String) : List String :=
  (defs.members n).flatMap (·.type.refs)

/-- One step of the reference closure. -/
def closeStep (defs : Types) (ns : List String) : List String :=
  (ns ++ ns.flatMap (directRefs defs)).dedup

/-- `n` and every struct type it refers to, transitively. `defs.length + 1` steps suffice:
each step that changes the list adds a name of `defs`. -/
def reachable (defs : Types) (n : String) : List String :=
  (closeStep defs)^[defs.length + 1] [n]

/-- The struct defs `n` refers to, transitively, without `n`, sorted by name. -/
def dependencies (defs : Types) (n : String) : List String :=
  ((reachable defs n).erase n).mergeSort (fun a b => decide (a ≤ b))

/-- `encodeType`: the struct `n`, then the referenced struct defs sorted by name. -/
def encodeType (defs : Types) (n : String) : String :=
  String.join ((n :: dependencies defs n).map fun m => encodeStruct m (defs.members m))

/-- `typeHash = keccak256(encodeType(typeOf(s)))`. -/
def typeHash (defs : Types) (n : String) : Nat :=
  keccak (utf8 (encodeType defs n))

/-! ## encodeData and hashStruct -/

/-- Two's complement in 256 bits: `intN` values are sign-extended to 256 bits. -/
def twos (v : Int) : Nat := (v % (2 ^ 256 : Int)).toNat

mutual
/-- The 32-byte encoding of one member value of type `t`. -/
def encodeValue (defs : Types) : Ty → Val → List UInt8
  | .uint _, .uint v => word v
  | .int _, .int v => word (twos v)
  | .bool, .bool b => word (if b then 1 else 0)
  | .address, .address a => word a
  | .fixedBytes _, .fixedBytes b => b ++ List.replicate (32 - b.length) 0
  | .bytes, .bytes b => word (keccak b)
  | .string, .string s => word (keccak (utf8 s))
  | .array t _, .array vs => word (keccak (encodeElems defs t vs))
  | .struct n, .struct fs =>
      word (keccak (word (typeHash defs n) ++ encodeFields defs (defs.members n) fs))
  | _, _ => []

/-- The concatenated encodings of array elements of type `t`. -/
def encodeElems (defs : Types) (t : Ty) : List Val → List UInt8
  | [] => []
  | v :: vs => encodeValue defs t v ++ encodeElems defs t vs

/-- The concatenated encodings of struct members, in the order of the type. -/
def encodeFields (defs : Types) : List Member → List Val → List UInt8
  | m :: ms, v :: vs => encodeValue defs m.type v ++ encodeFields defs ms vs
  | _, _ => []
end

/-- `encodeData(s)`: the encoded member values, in the order they appear in the type. -/
def encodeData (defs : Types) (n : String) (fields : List Val) : List UInt8 :=
  encodeFields defs (defs.members n) fields

/-- `hashStruct(s) = keccak256(typeHash ‖ encodeData(s))`. -/
def hashStruct (defs : Types) (n : String) (fields : List Val) : Nat :=
  keccak (word (typeHash defs n) ++ encodeData defs n fields)

/-! ## domainSeparator and the digest -/

/-- The `EIP712Domain` fields; absent fields are left out of the type. -/
structure Domain where
  name : Option String := none
  version : Option String := none
  chainId : Option Nat := none
  verifyingContract : Option Nat := none
  salt : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- The present fields, in the EIP's order, as members and values. -/
def Domain.fields (d : Domain) : List (Member × Val) :=
  (d.name.map fun v => (⟨.string, "name"⟩, Val.string v)).toList ++
  (d.version.map fun v => (⟨.string, "version"⟩, Val.string v)).toList ++
  (d.chainId.map fun v => (⟨.uint 256, "chainId"⟩, Val.uint v)).toList ++
  (d.verifyingContract.map fun v => (⟨.address, "verifyingContract"⟩, Val.address v)).toList ++
  (d.salt.map fun v => (⟨.fixedBytes 32, "salt"⟩, Val.fixedBytes v)).toList

/-- The `EIP712Domain` struct type of `d`. -/
def Domain.defs (d : Domain) : Types := [⟨"EIP712Domain", d.fields.map (·.1)⟩]

/-- `domainSeparator = hashStruct(eip712Domain)`. -/
def domainSeparator (d : Domain) : Nat :=
  hashStruct d.defs "EIP712Domain" (d.fields.map (·.2))

/-- A message: an instance of the struct type `primary` of `defs`. -/
structure Message where
  defs : Types
  primary : String
  fields : List Val
  deriving Repr

/-- `hashStruct(message)`. -/
def Message.hash (m : Message) : Nat := hashStruct m.defs m.primary m.fields

/-- The signed digest: `keccak256("\x19\x01" ‖ domainSeparator ‖ hashStruct(message))`. -/
def digest (d : Domain) (m : Message) : Nat :=
  keccak ([0x19, 0x01] ++ word (domainSeparator d) ++ word m.hash)

end Eip712
