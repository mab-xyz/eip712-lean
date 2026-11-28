import Lake
open Lake DSL

package «eip712» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main 7a4409fe3, the pin arbitrary-executor uses, so both
-- share one build. Only its keccak (`Contracts.ProofKit.keccakBytes`) is used.
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"7a4409fe360a2d348f88d6c748f3343c209341bb"

@[default_target]
lean_lib «Eip712» where
  globs := #[.andSubmodules `Eip712]
