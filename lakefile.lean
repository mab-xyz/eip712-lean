import Lake
open Lake DSL

package «eip712» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main dfc997f60, the pin arbitrary-executor uses, so both
-- share one build. Only its keccak (`Contracts.ProofKit.keccakBytes`) is used.
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"dfc997f605b29661de37a0a0698e8a4b2a064e82"

@[default_target]
lean_lib «Eip712» where
  globs := #[.andSubmodules `Eip712]
