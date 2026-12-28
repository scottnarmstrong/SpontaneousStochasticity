module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength

/-! # Law at the inviscid spreading scale -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- Pushforward by the positive-time coordinate divided by the inviscid spreading length. -/
@[expose] noncomputable def rescaledTimeLaw {d : ℕ} {gamma cstar : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (_ht : 0 < t) (L : PathLaw d) : ProbabilityMeasure (Vec d) := by
  let f : ContinuousPath (Vec d) → Vec d :=
    fun w => (inviscidSpreadingLength hgamma hcstar t)⁻¹ • ContinuousPath.eval t w
  have hf : Continuous f :=
    (ContinuousPath.continuous_eval t).const_smul (inviscidSpreadingLength hgamma hcstar t)⁻¹
  exact ⟨L.toMeasure.map f,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity
