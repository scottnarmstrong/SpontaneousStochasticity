module

import SpontaneousStochasticity.Proofs.ViscousPathFamilyProperties
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import MarkovProcess.Feller.Semigroup

/-! # Joint measurability and Feller properties of the viscous laws -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- For a fixed viscosity, the characterized families are jointly measurable
in the regular shell sample and the starting point, and each is C₀-Feller. -/
theorem viscousPathFamily_properties {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu : {v : ℝ // 0 < v}) :
    ∃ L : OmegaReg d gamma → Vec d → PathLaw d,
      (∀ j, IsViscousPathFamily hgamma j nu (L j)) ∧
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
      ∀ j, ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup :=
  by exact SpontaneousStochasticity.Proofs.viscousPathFamily_properties _hd hgamma nu

end SpontaneousStochasticity
