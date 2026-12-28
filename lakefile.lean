import Lake
open Lake DSL

package ExponentialEnergyKernel where
  version := v!"1.0.0"
  weakLeanArgs := #["--trust=0", "-M16384"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "c5ea00351c28e24afc9f0f84379aa41082b1188f"

@[default_target]
lean_lib ExponentialEnergyKernel where
  roots := #[`ExponentialEnergyKernel.WholePaperKernelRoot]
