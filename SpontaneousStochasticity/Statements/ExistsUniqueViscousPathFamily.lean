module

import SpontaneousStochasticity.Proofs.ExistsUniqueViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily

/-! # Well-definedness of the viscous laws -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization

/-- Existence and uniqueness of the positive-viscosity path family at every
regular sample. -/
theorem existsUniqueViscousPathFamily {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! L : Vec d → PathLaw d, IsViscousPathFamily hgamma j nu L :=
  by exact SpontaneousStochasticity.Proofs.existsUniqueViscousPathFamily _hd hgamma j nu

end SpontaneousStochasticity
