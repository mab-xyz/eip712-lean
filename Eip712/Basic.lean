import Contracts.ProofKit.Memory

namespace Eip712

/-- Keccak-256 of a byte string, as a word: Verity's `keccakBytes`. -/
abbrev keccak (bytes : List UInt8) : Nat := Contracts.ProofKit.keccakBytes bytes

end Eip712
