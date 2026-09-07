import Lake
open Lake DSL

package «dependent_nash_equilibrium» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0"

@[default_target]
lean_lib DependentNash where
  roots := #[
    `DependentNash.Basic,
    `DependentNash.Mixed,
    `DependentNash.Topology,
    `DependentNash.Existence,
    `DependentNash.Restricted,
    `DependentNash.Examples]

lean_lib Gametheory where
  roots := #[
    `Gametheory.Scarf,
    `Gametheory.ScarfPath,
    `Gametheory.Brouwer,
    `Gametheory.Brouwer_product]

@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]
