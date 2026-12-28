module

public import SpontaneousStochasticity.Statements.Defs.CurrentRelaxation

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal

/-- The equality case `Φ_k(u,w) = ⟨u,w⟩`, comparing in extended
nonnegative reals only after requiring the pairing to be nonnegative. -/
@[expose] noncomputable def IsEqualityCasePotential {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)}
    (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) : Prop :=
  let pairing := ∫ x in (Q : Set (Vec d)), u x * w x
  0 ≤ pairing ∧ currentRelaxation hgamma j u w = ENNReal.ofReal pairing

end SpontaneousStochasticity
