module

public import SpontaneousStochasticity.Riesz.WindowSamples
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Averaging the spatial Lᵖ norms of bounded realizations -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Grad
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem lpNorm_eq_rpow_riesz {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} {p : ℝ} (hp : 0 < p) (h : AEStronglyMeasurable f μ) :
    lpNorm f (ENNReal.ofReal p) μ = (∫ x, ‖f x‖ ^ p ∂μ) ^ p⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top h,
    ENNReal.toReal_ofReal hp.le]

private theorem windowedSampleLpNorm_pow
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B)
    {p : ℝ} (hp : 0 < p) (ω : ShellSequence d) :
    lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume ^ p =
      ∫ x in WithLp.toLp 2 ⁻¹' s, ‖shellRealization f ω x‖ ^ p := by
  have hm := memLp_rieszWindowedSample hs hfin hf hB ω (ENNReal.ofReal p)
  rw [lpNorm_eq_rpow_riesz hp hm.aestronglyMeasurable, ← Real.rpow_mul (integral_nonneg (fun _ => by positivity)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  let T := WithLp.toLp 2 ⁻¹' s
  rw [← integral_indicator ((PiLp.volume_preserving_toLp (Fin d)).measurable hs)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change ‖T.indicator (shellRealization f ω) x‖ ^ p =
    T.indicator (fun x => ‖shellRealization f ω x‖ ^ p) x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, Real.zero_rpow hp.ne']

/-- The windowed Lᵖ seminorm is measurable and bounded on the sample law. -/
theorem memLp_windowedSampleLpNorm
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B)
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω => lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume)
      (ENNReal.ofReal p) P.toMeasure := by
  let T := WithLp.toLp 2 ⁻¹' s
  let η : Measure (Vec d) := volume.restrict T
  have hT : volume T = volume s :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hs.nullMeasurableSet
  let : IsFiniteMeasure η := ⟨by rw [Measure.restrict_apply_univ, hT]; exact hfin.lt_top⟩
  let u (ω : ShellSequence d) := lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume
  have hu (ω : ShellSequence d) : u ω =
      (∫ x, ‖shellRealization f ω x‖ ^ p ∂η) ^ p⁻¹ := by
    rw [← windowedSampleLpNorm_pow hs hfin hf hB hp ω, ← Real.rpow_mul lpNorm_nonneg,
      mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hme : Measurable u := by
    rw [funext hu]
    have hm := ((measurable_shellRealization hf).norm.pow_const p).stronglyMeasurable
    exact (hm.integral_prod_right' (ν := η)).measurable.pow_const _
  apply MemLp.of_bound hme.aestronglyMeasurable (((volume s).toReal * B ^ p) ^ p⁻¹)
  refine ae_of_all _ fun ω => ?_
  change ‖u ω‖ ≤ _
  rw [Real.norm_of_nonneg (show 0 ≤ u ω from lpNorm_nonneg), hu]
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (inv_nonneg.mpr hp.le)
  calc
    _ ≤ ∫ _ : Vec d, B ^ p ∂η :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_const _)
        (ae_of_all _ fun _ => Real.rpow_le_rpow (norm_nonneg _) (hB _) hp.le)
    _ = _ := by
      rw [integral_const, measureReal_def]
      change (volume.restrict T Set.univ).toReal * B ^ p = _
      rw [Measure.restrict_apply_univ, hT]

/-- Stationarity identifies the expectation of the p-th power of the
windowed spatial Lᵖ seminorm. -/
theorem integral_windowedSampleLpNorm_pow
    (hP : ShellLaw d gamma cstar P)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B)
    {p : ℝ} (hp : 0 < p) :
    (∫ ω, lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume ^ p ∂P.toMeasure) =
      (volume s).toReal * ∫ ω, ‖f ω‖ ^ p ∂P.toMeasure := by
  let T := WithLp.toLp 2 ⁻¹' s
  let η : Measure (Vec d) := volume.restrict T
  have hT : volume T = volume s :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hs.nullMeasurableSet
  let : IsFiniteMeasure η := ⟨by rw [Measure.restrict_apply_univ, hT]; exact hfin.lt_top⟩
  have hLp : MemLp f (ENNReal.ofReal p) P.toMeasure :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hI := (memLp_shellRealization hLp hP η).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hI
  simp_rw [windowedSampleLpNorm_pow hs hfin hf hB hp]
  change (∫ ω, (∫ x, ‖shellRealization f ω x‖ ^ p ∂η) ∂P.toMeasure) = _
  rw [integral_integral hI]
  let S := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hS : Measurable S := measurable_shellRealization measurable_id
  have he : Measure.map S (P.toMeasure.prod η) = η Set.univ • P.toMeasure :=
    map_shell_shift_prod hP η
  have hm : AEStronglyMeasurable (fun ω => ‖f ω‖ ^ p) (Measure.map S (P.toMeasure.prod η)) :=
    (hf.norm.pow_const p).aestronglyMeasurable
  change (∫ z, ‖f (S z)‖ ^ p ∂P.toMeasure.prod η) = _
  rw [← integral_map hS.aemeasurable hm, he, integral_smul_measure]
  change (volume.restrict T Set.univ).toReal * _ = _
  rw [Measure.restrict_apply_univ, hT]

end SpontaneousStochasticity.Riesz
