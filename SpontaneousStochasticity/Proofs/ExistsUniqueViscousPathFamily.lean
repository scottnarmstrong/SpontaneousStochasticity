module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Deductions.Results.Viscous

/-! # Proof of `SpontaneousStochasticity.existsUniqueViscousPathFamily`

Existence and uniqueness of the positive-viscosity path family. -/

public section

namespace SpontaneousStochasticity.Proofs

open Homogenization
open SpontaneousStochasticity.Viscous

/-- The descended law exists at every start and is the unique family satisfying
the Markov and killed Dirichlet characterization. -/
theorem existsUniqueViscousPathFamily {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! L : Vec d → PathLaw d, IsViscousPathFamily hgamma j nu L :=
  SpontaneousStochasticity.Deductions.Results.existsUniqueViscousPathFamily hd hgamma j nu

end SpontaneousStochasticity.Proofs
