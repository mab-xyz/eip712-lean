import Eip712

/-!
Axiom check, run by `scripts/gates.sh` as `lake env lean scripts/Axioms.lean`.

Every theorem declared in an `Eip712` module may use only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); `sorryAx` and `Lean.ofReduceBool`
(`native_decide`) fail the check. Every theorem in `required` (the README's theorem list)
must exist, so renaming or deleting one fails too. Silent on success.
-/

open Lean Elab Command

/-- The theorems the README states. -/
def required : List Name := [
  `Eip712.digest_inj,
  `Eip712.digest_ne_of_domain_ne,
  `Eip712.domainSeparator_inj,
  `Eip712.Message.hash_inj,
  `Eip712.hashStruct_inj,
  `Eip712.encodeValue_inj,
  `Eip712.encodeType_head_inj,
  `Eip712.Ty.name_inj,
  `Eip712.Example.mail_wellTyped,
  `Eip712.Example.domain_wellTyped
]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  for n in required do
    unless env.contains n do
      problems := problems.push s!"missing theorem {n}"
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Eip712).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.filter (fun a => !standardAxioms.contains a)
    unless extra.isEmpty do
      problems := problems.push s!"{n} uses {extra.toList}"
  unless problems.isEmpty do
    throwError (String.intercalate "\n" problems.toList)
