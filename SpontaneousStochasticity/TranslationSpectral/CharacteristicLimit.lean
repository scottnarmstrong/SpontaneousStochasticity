module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Continuous limits of characteristic functions

This is the tightness and uniqueness step for constructing scalar spectral
measures by approximation on finite-dimensional frequency space.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Filter Set
open scoped Topology

/-- A pointwise limit of characteristic functions of probability measures that is
continuous at zero is the characteristic function of a unique probability measure. -/
theorem existsUnique_probabilityMeasure_charFun_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : ℕ → ProbabilityMeasure E) {f : E → ℂ}
    (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure E) t) atTop (𝓝 (f t))) :
    ∃! ν : ProbabilityMeasure E, charFun (ν : Measure E) = f := by
  have htight := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (μ n : Measure E)) hf h
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ν
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and]
  obtain ⟨ν, _, subseq, hsub, hν⟩ :=
    hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
  refine ⟨ν, funext fun t => ?_, fun η hη => ?_⟩
  · have hlim := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν) t
    exact tendsto_nhds_unique hlim ((h t).comp hsub.tendsto_atTop)
  · apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    rw [hη]
    funext t
    exact tendsto_nhds_unique ((h t).comp hsub.tendsto_atTop)
      ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν) t)

end SpontaneousStochasticity.TranslationSpectral
