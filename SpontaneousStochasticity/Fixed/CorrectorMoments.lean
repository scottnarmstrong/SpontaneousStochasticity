module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Combining the stationary and affine Dirichlet corrector moments -/

public section

namespace SpontaneousStochasticity.Fixed

open MeasureTheory Filter
open scoped ENNReal

/-- At each positive moment order, the affine Dirichlet bound uses the
defect moments at orders (p) and (2p). Adding the stationary oscillation
preserves the decay rate. -/
theorem fixed_corrector_moment_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p t H K A B : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g η : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (hη : AEStronglyMeasurable η μ)
    (hη₀ : ∀ᵐ ω ∂μ, 0 ≤ η ω) (hg₀ : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hdom : ∀ᵐ ω ∂μ, g ω ≤ H * η ω * (1 + η ω))
    (hf : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * t))
    (hη₁ : eLpNorm η (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * t))
    (hη₂ : eLpNorm η (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (B * t)) :
    eLpNorm (fun ω => f ω + g ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((K + H * (A + B ^ 2)) * t) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hsquare : eLpNorm (fun ω => η ω ^ (2 : ℕ)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B ^ 2 * t) := by
    have hh := eLpNorm_norm_rpow (p := ENNReal.ofReal p) η hη (q := (2 : ℝ)) (by norm_num)
    have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast _ 2
    have hform : eLpNorm (fun ω => η ω ^ (2 : ℕ)) (ENNReal.ofReal p) μ =
        eLpNorm η (ENNReal.ofReal (2 * p)) μ ^ (2 : ℕ) := by
      rw [← ENNReal.ofReal_mul hp₀.le, mul_comm p, hpow] at hh
      refine (eLpNorm_congr_ae ?_).trans hh
      filter_upwards [hη₀] with ω hω
      rw [Real.norm_of_nonneg hω, ← Real.rpow_natCast, Nat.cast_ofNat]
    rw [hform]
    refine (pow_le_pow_left' hη₂ 2).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ B * t), mul_pow]
    have ht' : t ^ 2 ≤ t := by simpa only [pow_two] using mul_le_of_le_one_right ht ht₁
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
  have hg' : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (H * ((A + B ^ 2) * t)) := by
    calc
      _ ≤ eLpNorm (H • (η + fun ω => η ω ^ (2 : ℕ))) (ENNReal.ofReal p) μ := by
        apply eLpNorm_mono_ae_real hg
        filter_upwards [hg₀, hdom] with ω h₀ hω
        rw [Real.norm_of_nonneg h₀]
        exact hω.trans_eq (by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)
      _ ≤ ENNReal.ofReal H *
          (eLpNorm η (ENNReal.ofReal p) μ + eLpNorm (fun ω => η ω ^ (2 : ℕ)) (ENNReal.ofReal p) μ) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hH]
        exact mul_le_mul_right (eLpNorm_add_le hp') _
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hH, add_mul, ENNReal.ofReal_add (mul_nonneg hA ht) (by positivity)]
        exact mul_le_mul_right (add_le_add hη₁ hsquare) _
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ := eLpNorm_add_le hp'
    _ ≤ _ := by
      rw [add_mul, mul_assoc, ENNReal.ofReal_add (mul_nonneg hK ht) (by positivity)]
      exact add_le_add hf hg'

end SpontaneousStochasticity.Fixed
