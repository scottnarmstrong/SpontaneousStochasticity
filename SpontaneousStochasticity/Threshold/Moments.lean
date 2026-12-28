module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Real moments from an exponential tail -/

public section

namespace SpontaneousStochasticity.Threshold

open MeasureTheory Set Filter
open scoped ENNReal

/-- A linear bound on the real moment root of the Gamma function, in
power form. -/
theorem exit_gamma_le_linear_pow {p : ℝ} (hp : 1 ≤ p) :
    Real.Gamma (p + 1) ≤ (4 * p) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := by positivity
  have hpoint (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      Real.exp (-x) * x ^ p ≤ (2 * p) ^ p * Real.exp (-(1 / 2) * x) := by
    have hx0 : 0 < x := hx
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ x / (2 * p))
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) hp0.le
    rw [← Real.exp_mul, Real.div_rpow hx0.le h2p.le,
      show x / (2 * p) * p = x / 2 by field_simp] at h
    have h' := (div_le_iff₀ (Real.rpow_pos_of_pos h2p p)).1 h
    calc
      _ ≤ Real.exp (-x) * (Real.exp (x / 2) * (2 * p) ^ p) :=
        mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm, show -x + x / 2 = -(1 / 2) * x by ring]
  have hG := Real.GammaIntegral_convergent (show 0 < p + 1 by linarith only [hp])
  rw [add_sub_cancel_right] at hG
  have hE := integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
  rw [Real.Gamma_eq_integral (show 0 < p + 1 by linarith only [hp]), add_sub_cancel_right]
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), (2 * p) ^ p * Real.exp (-(1 / 2) * x) :=
      setIntegral_mono_on hG (hE.const_mul _) measurableSet_Ioi hpoint
    _ = (2 * p) ^ p * 2 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
      norm_num
    _ ≤ (2 * p) ^ p * (2 : ℝ) ^ p :=
      mul_le_mul_of_nonneg_left
        (by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp)) (Real.rpow_nonneg h2p.le _)
    _ = _ := by rw [← Real.mul_rpow h2p.le (by norm_num), show 2 * p * 2 = 4 * p by ring]

private theorem exit_gamma_integrable_scaled {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(a * t))) (Ioi 0) := by
  have h0 := Real.GammaIntegral_convergent hp
  have h1 := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t) * t ^ (p - 1)) 0 ha).2 (by simpa only [mul_zero] using h0)
  refine IntegrableOn.congr_fun (h1.const_mul (a ^ (p - 1))⁻¹) ?_ measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  dsimp only
  rw [Real.mul_rpow ha.le ht0.le]
  have hne := (Real.rpow_pos_of_pos ha (p - 1)).ne'
  calc
    (a ^ (p - 1))⁻¹ * (Real.exp (-(a * t)) * (a ^ (p - 1) * t ^ (p - 1))) =
        ((a ^ (p - 1))⁻¹ * a ^ (p - 1)) * (t ^ (p - 1) * Real.exp (-(a * t))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Integrating an exponential tail bounds the moment by the rescaled
Gamma integral. -/
theorem lintegral_exit_moment_le_gamma {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ j, 0 ≤ f j) {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (htail : ∀ t > 0, μ {j | t < f j} ≤ ENNReal.ofReal (Real.exp (-(a * t)))) :
    (∫⁻ j, ENNReal.ofReal (f j ^ p) ∂μ) ≤ ENNReal.ofReal ((1 / a) ^ p * Real.Gamma (p + 1)) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hf0) hf.aemeasurable hp]
  calc
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * Real.exp (-(a * t))) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht0 : 0 < t := ht
      rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      exact mul_le_mul_right (htail t ht0) _
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (exit_gamma_integrable_scaled hp ha) ?_,
        ← ENNReal.ofReal_mul hp.le, Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha,
        Real.Gamma_add_one hp.ne']
      · congr 1
        ring
      · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
        have ht0 : 0 < t := ht
        positivity

/-- An exponential tail above a nonnegative onset bounds the real
(L^p) moment root by the onset plus (4p/a). -/
theorem eLpNorm_exit_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ j, 0 ≤ f j)
    {u0 p a : ℝ} (hu0 : 0 ≤ u0) (hp : 1 ≤ p) (ha : 0 < a)
    (htail : ∀ u ≥ u0, μ {j | u < f j} ≤ ENNReal.ofReal (Real.exp (-(a * u)))) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (u0 + 4 * p / a) := by
  let g : Ω → ℝ := fun j => max (f j - u0) 0
  have hg : Measurable g := (hf.sub_const _).max measurable_const
  have hg0 (j : Ω) : 0 ≤ g j := le_max_right _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hgtail (t : ℝ) (ht : 0 < t) :
      μ {j | t < g j} ≤ ENNReal.ofReal (Real.exp (-(a * t))) := by
    have he : {j | t < g j} = {j | t + u0 < f j} := by
      ext j
      change t < max (f j - u0) 0 ↔ t + u0 < f j
      rw [lt_max_iff, or_iff_left ht.not_gt, lt_sub_iff_add_lt]
    rw [he]
    refine (htail _ (le_add_of_nonneg_left ht.le)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h := mul_nonneg ha.le hu0
    rw [mul_add]
    linarith only [h]
  have hbound := lintegral_exit_moment_le_gamma μ hg hg0 hp0 ha hgtail
  have hgNorm : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (4 * p / a) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, one_div]
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hg0 _)]
    have he (j : Ω) : ENNReal.ofReal (g j) ^ p = ENNReal.ofReal (g j ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg (hg0 j) hp0.le
    simp_rw [he]
    have hpow : (1 / a) ^ p * Real.Gamma (p + 1) ≤ (4 * p / a) ^ p := by
      rw [div_eq_mul_inv (4 * p), mul_comm (4 * p), ← one_div a,
        Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (exit_gamma_le_linear_pow hp) (by positivity)
    refine (ENNReal.rpow_le_rpow (hbound.trans (ENNReal.ofReal_le_ofReal hpow))
      (inv_nonneg.mpr hp0.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hp0.le),
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  calc
    _ ≤ eLpNorm ((fun _ : Ω => u0) + g) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono hf.aestronglyMeasurable
      intro j
      rw [Pi.add_apply, Real.norm_of_nonneg (hf0 j), Real.norm_of_nonneg (add_nonneg hu0 (hg0 j))]
      have hj := le_max_left (f j - u0) (0 : ℝ)
      linarith only [hj]
    _ ≤ eLpNorm (fun _ : Ω => u0) (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ :=
      eLpNorm_add_le hp1
    _ ≤ _ := by
      rw [eLpNorm_const u0 (ENNReal.ofReal_ne_zero_iff.mpr hp0) (NeZero.ne μ),
        measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg hu0,
        ENNReal.ofReal_add hu0 (by positivity)]
      exact add_le_add_right hgNorm _

end SpontaneousStochasticity.Threshold
