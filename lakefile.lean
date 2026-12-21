import Lake
open Lake DSL

package NetworkArithmeticTensorGeometry where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require lemmata from git
  "https://github.com/ZIB-IOL/lemmata.git" @ "a2dd430f283febd755a6ee6932d0b0fdabfb330c" / "lean"
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

require natg from "vendor"

-- A replay starts at lake build. Prepare the pinned sources before reading imports.
target prepareSources pkg : Unit := Job.async do
  proc { cmd := "bash", args := #["scripts/prepare.sh", "--from-lake"], cwd := some pkg.dir }

@[default_target]
lean_lib NetworkArithmeticTensorGeometry where
  needs := #[prepareSources]
