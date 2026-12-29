import Lake
open Lake DSL

/-! Lean formalization of S. Armstrong, A. Bou-Rabee and T. Kuusi, *Spontaneous stochasticity and anomalous
dissipation in self-similar random incompressible flows*. The dependencies are pinned to exact commits. -/

package «spontaneous_stochasticity» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`warn.classDefReducibility, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require «MarkovProcess» from git
  "https://github.com/scottnarmstrong/MarkovProcess.git" @ "666cda029098a1106914fc9fa7abd1727573284a"

require «superdiffusion_formalization» from git
  "https://github.com/scottnarmstrong/Superdiffusion.git" @ "880be9a90376a8fcf233b71d2716d55be46e9b5f"

/-- The library. The main theorems are in `SpontaneousStochasticity/Statements`. -/
@[default_target]
lean_lib «SpontaneousStochasticity» where
  globs := #[.andSubmodules `SpontaneousStochasticity]

/-- The statements of the main theorems with `sorry` (Challenge), and with the proofs of the library (Solution). The proof in
`Comparator/Selection` also uses modules of the library `SuperdiffusionAudit` in the dependency Superdiffusion. -/
@[default_target]
lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
