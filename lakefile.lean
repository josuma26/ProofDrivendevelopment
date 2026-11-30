import Lake
open Lake DSL

-- Aeneas Lean library (pinned via ~/.pdd-tools/aeneas checkout; see tools/setup.sh)
require aeneas from "../../.pdd-tools/aeneas/backends/lean"

package «pdd» where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Gen where
  srcDir := "gen"
  globs := #[.submodules `Gen]

lean_lib Proofs where
  srcDir := "proofs"
  globs := #[.submodules `Proofs]
