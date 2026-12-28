module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # From extended Lᵖ moments to power integrals -/

public section

namespace SpontaneousStochasticity.Composite

open MeasureTheory
open scoped ENNReal

/-- A nonnegative real moment bound gives an integrable power and bounds its expectation. -/
theorem composite_moment_power_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ₀ : ∀ ω, 0 ≤ Z ω) {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (hn : 0 < n)
    (hZ : eLpNorm Z (n : ℝ≥0∞) μ ≤ ENNReal.ofReal A) :
    Integrable (fun ω => (Z ω) ^ n) μ ∧ (∫ ω, (Z ω) ^ n ∂μ) ≤ A ^ n := by
  have hm : MemLp Z (n : ℝ≥0∞) μ := memLp_iff.mpr (hZ.trans_lt ENNReal.ofReal_lt_top)
  have hZp : (fun ω => ‖Z ω‖ ^ (n : ℝ)) = fun ω => Z ω ^ n := by
    funext ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ₀ ω)]
    exact Real.rpow_natCast _ _
  have hi := hm.integrable_norm_pow (p := n) hn.ne'
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hZ₀ _)] at hi
  refine ⟨hi, ?_⟩
  have h := eLpNorm_norm_rpow (p := 1) Z hm.aestronglyMeasurable (by exact_mod_cast hn : (0 : ℝ) < n)
  rw [hZp, one_mul, ENNReal.ofReal_natCast] at h
  have h' : eLpNorm (fun ω => Z ω ^ n) 1 μ ≤ ENNReal.ofReal (A ^ n) := by
    rw [h, show (eLpNorm Z (n : ℝ≥0∞) μ) ^ (n : ℝ) = (eLpNorm Z (n : ℝ≥0∞) μ) ^ n from ENNReal.rpow_natCast _ _,
      ENNReal.ofReal_pow hA]
    exact pow_le_pow_left' hZ _
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at h'
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => pow_nonneg (hZ₀ ω) _)) hi.aestronglyMeasurable]
  have hE : (∫⁻ ω, ENNReal.ofReal (Z ω ^ n) ∂μ) ≤ ENNReal.ofReal (A ^ n) := by
    convert h' using 2
    funext ω
    exact Real.enorm_ofReal_of_nonneg (pow_nonneg (hZ₀ ω) _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Dividing by a positive deterministic scale divides the extended moment bound. -/
theorem composite_eLpNorm_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {a B : ℝ} {r : ℝ≥0∞}
    (ha : 0 < a) (h : eLpNorm X r μ ≤ ENNReal.ofReal (B * a)) :
    eLpNorm (fun ω => X ω / a) r μ ≤ ENNReal.ofReal B := by
  have he : (fun ω => X ω / a) = a⁻¹ • X := by
    funext ω
    change X ω / a = a⁻¹ * X ω
    rw [div_eq_mul_inv, mul_comm]
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (B * a) := mul_le_mul_right h _
    _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), mul_comm B a, ← mul_assoc,
      inv_mul_cancel₀ ha.ne', one_mul]

/-- The order-two moment of a squared quantity can be read from its
squared extended norm without any finiteness assumption in advance. -/
theorem composite_enorm_le_of_sq_le {x y : ℝ≥0∞}
    (h : x ^ (2 : ℕ) ≤ y ^ (2 : ℕ)) : x ≤ y := by
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using h'

end SpontaneousStochasticity.Composite
