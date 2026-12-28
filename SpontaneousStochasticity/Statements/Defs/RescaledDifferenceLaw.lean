module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Difference law at the inviscid spreading scale -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- The rescaled difference of the time coordinates of two independent paths of law `L`. -/
@[expose] noncomputable def rescaledDifferenceLaw {d : ℕ} {gamma cstar : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (_ht : 0 < t) (L : PathLaw d) : ProbabilityMeasure (Vec d) := by
  let f : ContinuousPath (Vec d) × ContinuousPath (Vec d) → Vec d :=
    fun w => (inviscidSpreadingLength hgamma hcstar t)⁻¹ •
      (ContinuousPath.eval t w.1 - ContinuousPath.eval t w.2)
  have hf : Continuous f := by
    dsimp only [f]
    exact (((ContinuousPath.continuous_eval t).comp
      (continuous_fst : Continuous (Prod.fst :
        ContinuousPath (Vec d) × ContinuousPath (Vec d) → ContinuousPath (Vec d)))).sub
      ((ContinuousPath.continuous_eval t).comp continuous_snd)).const_smul
        (inviscidSpreadingLength hgamma hcstar t)⁻¹
  exact ⟨(L.toMeasure.prod L.toMeasure).map f,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity
