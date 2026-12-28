module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Real

/-! # Hölder bounds for the contribution of the exceptional event -/

public section

namespace SpontaneousStochasticity.Defect

open MeasureTheory
open scoped ENNReal

/-- The contribution supported on a measurable event costs a factor
`μ.real E ^ (1 / (2 * p))` in the Lᵖ norm. -/
theorem finiteCutoff_exceptional_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {E : Set Ω} (hE : MeasurableSet E) {p B ε : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (hbig : eLpNorm X (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal B)
    (hε : 0 ≤ ε) (hprob : μ.real E ≤ ε) :
    eLpNorm (E.indicator X) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B * ε ^ (1 / (2 * p))) := by
  have hp2 : 0 ≤ 2 * p := by positivity
  have hpq : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) := ENNReal.ofReal_le_ofReal (by linarith)
  have he : 1 / p - 1 / (2 * p) = 1 / (2 * p) := by
    field_simp [hp.ne']; ring
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hE]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hX.restrict).trans ?_
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hp2, he, Measure.restrict_apply_univ]
  have hμ : μ E ≤ ENNReal.ofReal ε := by
    rw [← ofReal_measureReal (measure_ne_top μ E)]
    exact ENNReal.ofReal_le_ofReal hprob
  have he' : 0 ≤ 1 / (2 * p) := by positivity
  rw [ENNReal.ofReal_mul hB, ← ENNReal.ofReal_rpow_of_nonneg hε he']
  exact mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans hbig) (ENNReal.rpow_le_rpow hμ he')

/-- A pointwise bound on the good event and an L²ᵖ envelope on the bad
event combine into an Lᵖ bound. The exceptional set can be arbitrary. -/
theorem finiteCutoff_good_bad_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (E : Set Ω)
    {p M B ε : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hgood : ∀ ω ∉ E, ‖X ω‖ ≤ M) (hdom : ∀ ω, ‖X ω‖ ≤ Y ω)
    (hbig : eLpNorm Y (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal B) (hprob : μ.real E ≤ ε) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M + B * ε ^ (1 / (2 * p))) := by
  let S := toMeasurable μ E
  have hS : MeasurableSet S := measurableSet_toMeasurable μ E
  have hES : E ⊆ S := subset_toMeasurable μ E
  have hSp : μ.real S ≤ ε := by
    rw [Measure.real, measure_toMeasurable]
    exact hprob
  let W : Ω → ℝ := (fun _ => M) + S.indicator Y
  have he : ∀ ω, ‖X ω‖ ≤ W ω := by
    intro ω
    by_cases hw : ω ∈ S
    · simp only [W, Pi.add_apply, Set.indicator_of_mem hw]
      exact (hdom ω).trans (le_add_of_nonneg_left hM)
    · simpa only [W, Pi.add_apply, Set.indicator_of_notMem hw, add_zero] using
        hgood ω (fun h => hw (hES h))
  have hnorm := eLpNorm_mono_real (p := ENNReal.ofReal p) hX he
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hsum := eLpNorm_add_le (f := fun _ : Ω => M) (g := S.indicator Y) (μ := μ) hp'
  have htail := finiteCutoff_exceptional_eLpNorm hY hS (zero_lt_one.trans_le hp) hB hbig hε hSp
  have hconst : eLpNorm (fun _ : Ω => M) (ENNReal.ofReal p) μ = ENNReal.ofReal M := by
    rw [eLpNorm_const M ((lt_of_lt_of_le zero_lt_one hp').ne') (NeZero.ne μ)]
    simp [← ofReal_norm, Real.norm_of_nonneg hM]
  rw [ENNReal.ofReal_add hM (mul_nonneg hB (Real.rpow_nonneg hε _))]
  exact hnorm.trans (hsum.trans (add_le_add hconst.le htail))

end SpontaneousStochasticity.Defect
