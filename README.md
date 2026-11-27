# eip712-lean

A Lean 4 model of [EIP-712](https://eips.ethereum.org/EIPS/eip-712) (typed structured data hashing
and signing), with a proof that the encoding is injective up to a Keccak-256 collision, and
conformance vectors cross-checked against two independent implementations.

Built on [Verity](https://github.com/lfglabs-dev/verity) for Keccak-256
(`Contracts.ProofKit.keccakBytes`), so Verity contracts can state "this is the EIP-712 digest"
against it. [arbitrary-executor](https://github.com/mab-xyz/smart-account-verity) does.

## What is modelled

`Eip712/Basic.lean`, section by section from the EIP:

- types: `uintN`, `intN`, `bool`, `address`, `bytesN`, `bytes`, `string`, struct references
  (recursive types included), fixed `T[n]` and dynamic `T[]` arrays, nested arrays;
- `encodeType` (the struct, then the struct types it refers to, transitively, sorted by name),
  `typeHash`, `encodeData`, `hashStruct`;
- `domainSeparator` from any subset of `name`, `version`, `chainId`, `verifyingContract`,
  `salt`, in the EIP's order;
- `digest = keccak256("\x19\x01" ‖ domainSeparator ‖ hashStruct(message))`.

Where the EIP's text is silent, the model does what eth-account and viem do, and the vectors
check it:

- "sorted by name" is code point order (`Alpha` < `Beta` < `zeta`);
- an array, fixed or dynamic, is `keccak256` of the concatenated element encodings, with no
  length; a struct element encodes as its `hashStruct`;
- `bytes32` is encoded as is; `bytes1`…`bytes31` are right-padded with zeros;
- `intN` is sign-extended (two's complement in 256 bits).

## Theorems

`Eip712/Injective.lean`. `Collision` is "two different byte strings with the same keccak256".

| theorem | statement |
|---|---|
| `digest_inj` | well-typed `(d₁, m₁)`, `(d₂, m₂)` with the same digest: `d₁ = d₂` and `m₁.Same m₂` (same primary type name, same `encodeType`, same field values), or a `Collision` |
| `digest_ne_of_domain_ne` | different well-typed domains give different digests, or a `Collision` (domain separation: chain id, contract, name, version, salt) |
| `domainSeparator_inj` | equal domain separators: equal domains, or a `Collision` |
| `Message.hash_inj` | equal `hashStruct`s of messages: `Same`, or a `Collision` |
| `hashStruct_inj` | the same for any struct: same name, `encodeType`, members and values |
| `encodeValue_inj` | one member value: equal 32-byte encodings at one type, equal values, or a `Collision` |
| `encodeType_head_inj` | equal `encodeType` strings: the same struct name and members (`Eip712/Names.lean`) |
| `Ty.name_inj` | a valid type is determined by its name (`uint8[2][]`, `Person`, …) |
| `Example.mail_wellTyped`, `Example.domain_wellTyped` | the EIP's own Mail example meets the hypotheses: they are not vacuous |

Hypotheses (`Message.WellTyped`, `Domain.WellTyped`, `HasType`):

- names are Solidity identifiers (`[A-Za-z_$][A-Za-z0-9_$]*`), and a struct is not named like a
  type (`uint256`, `bytes`, …);
- values are in range: `uintN` below `2^N`, `intN` in `[-2^(N-1), 2^(N-1))`, `address` below
  `2^160`, `bytesN` of `N` bytes, `T[n]` of `n` elements, one value per struct member;
- `N` is a multiple of 8 from 8 to 256 for `uintN`/`intN`, from 1 to 32 for `bytesN`.

Every theorem uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
there is no `sorry` and no `native_decide`. The type definitions on the two sides of
`digest_inj` may differ in struct types the message does not use.

## Conformance vectors

`vectors/cases.json` holds 8 cases in the `eth_signTypedData` JSON format:

- the EIP's Mail/Person example, whose values are also in the EIP's `Example.js`;
- arbitrary-executor's `Execute` message, whose digest is also checked there against `cast`;
- every atomic kind at both bounds, including negative ints and non-ASCII strings;
- arrays of every element kind, including empty, fixed, nested and struct arrays;
- dependency sorting, a recursive type, a struct with no members;
- domains with 1, 2, 4 and 5 fields.

`scripts/check-vectors.py` computes `domainSeparator`, `hashStruct` and the digest of each case
with [eth-account](https://github.com/ethereum/eth-account) (Python) and
[viem](https://viem.sh) (JavaScript), fails if they disagree, and renders
`Eip712/Vectors.lean`. There, 40 `#guard` checks (`encodeType`, `typeHash`, domain separator,
`hashStruct`, digest) are evaluated by `lake build`.

## Using it

```lean
-- lakefile.lean
require eip712 from git "https://github.com/mab-xyz/eip712-lean.git"@"<commit>"
```

Use the same Verity commit as `lakefile.lean` here (`check-pins.py` in your project checks the
manifest).

## Trust base

- Lean, Mathlib and Verity's Keccak-256 implementation (`KeccakEngine.keccak256`). No property of
  keccak is assumed: collisions appear as a disjunct of the theorems, not as a hypothesis.
- The model's reading of the EIP. The vectors check it against eth-account and viem on the cases
  above; they do not cover every type.

## Reproduce

```sh
git config core.hooksPath .githooks   # once per clone: check-pins.py before every commit
scripts/gates.sh                      # silent, exit 0 = every check below passed
```

`scripts/gates.sh` runs, logging to `.gates/`, and fails on any warning:

- `scripts/check-pins.py`, and the hook is enabled (outside CI);
- `lake build`, which runs the vectors, with no `sorry`;
- every `.lean` file recompiled with no output (a cached build does not replay warnings);
- `scripts/Axioms.lean`: standard axioms only, the theorems above present;
- `scripts/check-vectors.py`: the two references agree, and `Eip712/Vectors.lean` is current.
  It creates `.venv` from `requirements-vectors.txt` and `node_modules` from `package-lock.json`.
