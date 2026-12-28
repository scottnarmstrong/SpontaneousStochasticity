module

public import SpontaneousStochasticity.Statements.Defs.CurrentResidual

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Trial energy at viscosity `ν`, with Euclidean vector norms and
unnormalized Lebesgue measure. -/
@[expose] noncomputable def currentEnergy {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)} (nu : {v : ℝ // 0 < v})
    (v : H1Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q) : ℝ≥0∞ :=
  let mu := volume.restrict (Q : Set (Vec d))
  ENNReal.ofReal nu.1 *
    eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 mu ^ 2 +
  (ENNReal.ofReal nu.1)⁻¹ * eLpNorm (currentResidual hgamma j v current) 2 mu ^ 2

end SpontaneousStochasticity
