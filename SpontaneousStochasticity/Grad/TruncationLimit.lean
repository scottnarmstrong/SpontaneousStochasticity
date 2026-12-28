module

public import SpontaneousStochasticity.Grad.Truncation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Strong convergence on bounded stationary tests

The smooth cutoff tends to one pointwise. Its error is dominated by the
untruncated skew coefficient, so bounded tests can be multiplied before
taking the (L^2) limit.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem aestronglyMeasurable_truncated_coefficient (R : ℝ)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : AEStronglyMeasurable K P.toMeasure) :
    AEStronglyMeasurable (fun ω => shellSkewTruncate R (K ω)) P.toMeasure :=
  (shellSkewCutoff.continuous.comp_aestronglyMeasurable
    ((continuous_id.div_const R).comp_aestronglyMeasurable hK.norm)).smul hK

/-- Truncating a square-integrable coefficient preserves square integrability. -/
theorem memLp_shellSkewTruncate_two (R : ℝ)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : MemLp K 2 P.toMeasure) :
    MemLp (fun ω => shellSkewTruncate R (K ω)) 2 P.toMeasure := by
  apply hK.norm.mono' (aestronglyMeasurable_truncated_coefficient R hK.aestronglyMeasurable)
  exact Eventually.of_forall fun ω => by
    rw [shellSkewTruncate, norm_smul, Real.norm_of_nonneg shellSkewCutoff.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) shellSkewCutoff.le_one

/-- The truncated coefficients converge strongly in stationary (L^2). -/
theorem tendsto_shellSkewTruncate_two
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : MemLp K 2 P.toMeasure) :
    Tendsto (fun n : ℕ => (memLp_shellSkewTruncate_two ((n : ℝ) + 1) hK).toLp
      (fun ω => shellSkewTruncate ((n : ℝ) + 1) (K ω))) atTop (𝓝 (hK.toLp K)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n : ℕ =>
    memLp_shellSkewTruncate_two ((n : ℝ) + 1) hK) K hK).2
  let f (n : ℕ) (ω : ShellSequence d) := shellSkewTruncate ((n : ℝ) + 1) (K ω) - K ω
  have hf (n : ℕ) : AEStronglyMeasurable (f n) P.toMeasure :=
    (memLp_shellSkewTruncate_two ((n : ℝ) + 1) hK).aestronglyMeasurable.sub hK.aestronglyMeasurable
  have hb (n : ℕ) (ω : ShellSequence d) : ‖f n ω‖ ≤ ‖K ω‖ := by
    let c := shellSkewCutoff (‖K ω‖ / ((n : ℝ) + 1))
    change ‖c • K ω - K ω‖ ≤ ‖K ω‖
    have hc₁ : c ≤ 1 := shellSkewCutoff.le_one
    have hc₀ : 0 ≤ c := shellSkewCutoff.nonneg
    rw [← show (c - 1) • K ω = c • K ω - K ω by
      apply ContinuousLinearMap.ext
      intro x
      change (c - 1) • K ω x = c • K ω x - K ω x
      rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hc₁)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hc₀])
  have ha (ω : ShellSequence d) : ∀ᶠ n : ℕ in atTop, f n ω = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖K ω‖] with n hn
    change shellSkewTruncate ((n : ℝ) + 1) (K ω) - K ω = 0
    rw [shellSkewTruncate_eq_self_of_norm_le (by positivity)
      (hn.trans (le_add_of_nonneg_right zero_le_one)), sub_self]
  have hdom : (∫⁻ ω, ‖K ω‖ₑ ^ (2 : ℝ) ∂P.toMeasure) ≠ ∞ := by
    have hh := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hK.aestronglyMeasurable
    have he : eLpNorm K 2 P.toMeasure ^ (2 : ℝ) =
        ∫⁻ ω, ‖K ω‖ₑ ^ (2 : ℝ) ∂P.toMeasure := by simpa using hh
    rw [← he, ENNReal.rpow_two]
    exact ENNReal.pow_ne_top hK.ne
  have hlim : Tendsto (fun n => ∫⁻ ω, ‖f n ω‖ₑ ^ (2 : ℝ) ∂P.toMeasure) atTop (𝓝 0) := by
    have hh := tendsto_lintegral_of_dominated_convergence'
      (μ := P.toMeasure) (f := fun _ => 0) (fun ω => ‖K ω‖ₑ ^ (2 : ℝ))
      (fun n => ((hf n).enorm.pow_const _))
      (fun n => Eventually.of_forall fun ω =>
        ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr (hb n ω)) (by norm_num))
      hdom (Eventually.of_forall fun ω => tendsto_const_nhds.congr'
        ((ha ω).mono fun n hn => by
          change 0 = ‖f n ω‖ₑ ^ (2 : ℝ)
          simp only [hn, enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero,
            ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]))
    simpa only [lintegral_zero] using hh
  have hroot := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (c := 1) ENNReal.one_ne_top (y := 1 / 2) (by norm_num)).comp hlim
  change Tendsto (fun n => eLpNorm (f n) 2 P.toMeasure) atTop (𝓝 0)
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf _),
    ENNReal.toReal_ofNat]
  simpa only [Function.comp_def, one_mul] using hroot

end SpontaneousStochasticity.Grad
