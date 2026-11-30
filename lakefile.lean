import Lake
open Lake DSL

-- Aeneas Lean library (pinned via ~/.pdd-tools/aeneas checkout; see tools/setup.sh)
require aeneas from "../../.pdd-tools/aeneas/backends/lean"

package «pdd» where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib PDD where
  srcDir := "spec"
  roots := #[`PDD]

lean_lib Spec where
  srcDir := "spec"
  globs := #[.one `Spec, .submodules `Spec]

lean_lib Gen where
  srcDir := "gen"
  globs := #[.submodules `Gen]

lean_lib Proofs where
  srcDir := "proofs"
  globs := #[.one `Proofs, .submodules `Proofs]
