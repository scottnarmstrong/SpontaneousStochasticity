module

public import MarkovProcess.Semigroup.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of the integrated scalar orbits -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter MarkovProcess.Semigroup MeasureTheory Set
open scoped NNReal Topology

/-- Integrating the strongly convergent contraction orbits on a finite time
interval preserves their strong convergence. -/
theorem dissipation_timeIntegral_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (Sν : ι → StronglyContinuousContractionSemigroup E)
    (S : StronglyContinuousContractionSemigroup E) (f : E)
    (hconv : ∀ t : ℝ≥0, 0 < t → Tendsto (fun ν => Sν ν t f) l (𝓝 (S t f)))
    (s : ℝ≥0) :
    Tendsto (fun ν => ∫ t in (0 : ℝ)..(s : ℝ), Sν ν t.toNNReal f) l
      (𝓝 (∫ t in (0 : ℝ)..(s : ℝ), S t.toNNReal f)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun _ => ‖f‖)
  · exact Eventually.of_forall fun ν =>
      ((Sν ν).continuous f |>.comp continuous_real_toNNReal).aestronglyMeasurable
  · exact Eventually.of_forall fun ν => Eventually.of_forall fun t _ =>
      (Sν ν).norm_apply_le t.toNNReal f
  · exact intervalIntegrable_const
  · have hs : (0 : ℝ) ≤ s := s.property
    rw [uIoc_of_le hs]
    exact Eventually.of_forall fun t ht => hconv t.toNNReal (Real.toNNReal_pos.mpr ht.1)

end SpontaneousStochasticity.DissipationTheorem
