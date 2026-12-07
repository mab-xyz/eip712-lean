import Lake
open Lake DSL

package «eip712» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main aa457af15, the pin arbitrary-executor uses, so both
-- share one build. Only its keccak (`Contracts.ProofKit.keccakBytes`) is used.
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"aa457af15645dd582c4c94f11b919a000b1d1c72"

@[default_target]
lean_lib «Eip712» where
  globs := #[.andSubmodules `Eip712]
