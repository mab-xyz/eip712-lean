import Eip712.Injective

/-!
# The EIP's own example

`Mail`/`Person` from the EIP's `eth_signTypedData` example. The expected values are those of
`assets/eip-712/Example.js` and `Example.sol` in https://github.com/ethereum/EIPs.
-/

namespace Eip712.Example

def defs : Types :=
  [⟨"Person", [⟨.string, "name"⟩, ⟨.address, "wallet"⟩]⟩,
   ⟨"Mail", [⟨.struct "Person", "from"⟩, ⟨.struct "Person", "to"⟩, ⟨.string, "contents"⟩]⟩]

def domain : Domain :=
  { name := "Ether Mail", version := "1", chainId := some 1,
    verifyingContract := some 0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC }

def mail : Message :=
  { defs, primary := "Mail",
    fields := [.struct [.string "Cow", .address 0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826],
               .struct [.string "Bob", .address 0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB],
               .string "Hello, Bob!"] }

#guard encodeType defs "Mail" = "Mail(Person from,Person to,string contents)Person(string name,address wallet)"
#guard typeHash defs "Mail" = 0xa0cedeb2dc280ba39b857546d74f5549c3a1d7bdc2dd96bf881f76108e23dac2
#guard domainSeparator domain = 0xf2cee375fa42b42143804025fc449deafd50cc031ca257e0b194a650a912090f
#guard mail.hash = 0xc52c0ee5d84264471806290a3f2c4cecfc5490626bf912d01f240d7a274b371e
#guard digest domain mail = 0xbe609aee343fb3c4b28e1df9e632fca64fcfaede20f02e86244efddf30957bd2

/-! The hypotheses of `digest_inj` hold of the EIP's example, so the theorem is not vacuous. -/

theorem mail_wellTyped : mail.WellTyped where
  defs := by decide
  primary := by decide
  fields := by
    simp [mail, defs, Types.members, FieldsHave, HasType]
    decide

theorem domain_wellTyped : domain.WellTyped where
  chainId := by simp [domain]
  verifyingContract := by simp [domain]
  salt := by simp [domain]

end Eip712.Example
