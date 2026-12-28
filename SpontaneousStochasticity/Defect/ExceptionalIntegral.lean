module

public import SpontaneousStochasticity.Defect.ExceptionalLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The real-integral form of the exceptional-event estimate -/

public section

namespace SpontaneousStochasticity.Defect

open MeasureTheory
open scoped ENNReal

/-- A nonnegative response with an L² bound contributes at most that
bound times the square root of the probability of an exceptional event. -/
theorem finiteCutoff_integral_exceptional_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {E : Set Ω} (hE : MeasurableSet E) {B ε : ℝ} (hB : 0 ≤ B)
    (hbig : eLpNorm X 2 μ ≤ ENNReal.ofReal B) (hε : 0 ≤ ε) (hprob : μ.real E ≤ ε) :
    Integrable (E.indicator X) μ ∧ ∫ ω, E.indicator X ω ∂μ ≤ B * Real.sqrt ε := by
  have hp : MemLp X 2 μ := hbig.trans_lt ENNReal.ofReal_lt_top
  have hs := finiteCutoff_exceptional_eLpNorm hp.aestronglyMeasurable hE
    (p := 1) zero_lt_one hB (by simpa using hbig) hε hprob
  norm_num only [ENNReal.ofReal_one, mul_one] at hs
  have hI : MemLp (E.indicator X) 1 μ := hs.trans_lt ENNReal.ofReal_lt_top
  refine ⟨memLp_one_iff_integrable.mp hI, ?_⟩
  have he (ω : Ω) : ‖E.indicator X ω‖ = E.indicator X ω := by
    exact Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hX _) _)
  rw [hI.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top] at hs
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, he] at hs
  rw [Real.sqrt_eq_rpow]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (by positivity))).mp hs

/-- If a nonnegative integrable quantity is controlled by another on
the good event, only the exceptional piece needs a second moment. -/
theorem finiteCutoff_integral_good_bad_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXi : Integrable X μ) (hYi : Integrable Y μ) (hY : ∀ ω, 0 ≤ Y ω)
    (E : Set Ω) {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hgood : ∀ ω ∉ E, X ω ≤ A * Y ω)
    (hbig : eLpNorm X 2 μ ≤ ENNReal.ofReal B) (hprob : μ.real E ≤ ε)
    (hX : ∀ ω, 0 ≤ X ω) :
    (∫ ω, X ω ∂μ) ≤ A * (∫ ω, Y ω ∂μ) + B * Real.sqrt ε := by
  let S := toMeasurable μ E
  have hS : MeasurableSet S := measurableSet_toMeasurable μ E
  have hSp : μ.real S ≤ ε := by
    rw [Measure.real, measure_toMeasurable]
    exact hprob
  obtain ⟨hSi, hSE⟩ := finiteCutoff_integral_exceptional_le hX hS hB hbig hε hSp
  have hle (ω : Ω) : X ω ≤ A * Y ω + S.indicator X ω := by
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      exact le_add_of_nonneg_left (mul_nonneg hA (hY ω))
    · rw [Set.indicator_of_notMem hw, add_zero]
      exact hgood ω (fun h => hw (subset_toMeasurable μ E h))
  have h := integral_mono hXi ((hYi.const_mul A).add hSi) hle
  change _ ≤ ∫ ω, A * Y ω + S.indicator X ω ∂μ at h
  rw [integral_add (hYi.const_mul A) hSi, integral_const_mul] at h
  exact h.trans (add_le_add (le_refl _) hSE)

end SpontaneousStochasticity.Defect
