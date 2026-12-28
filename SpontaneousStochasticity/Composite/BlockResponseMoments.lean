module

public import SpontaneousStochasticity.Composite.MomentPower
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Averaging the perturbation bound on a base tile -/

public section

namespace SpontaneousStochasticity.Composite

open MeasureTheory
open scoped ENNReal

private theorem mean_response_polynomial {x H L K γ ℓ G : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hℓ : 0 ≤ ℓ)
    (hx : 0 ≤ x) (hH₀ : 0 ≤ H) (hL₀ : 0 ≤ L) (hK₀ : 0 ≤ K) (hG : 1 ≤ G)
    (hH : H ≤ Real.sqrt γ * G) (hL : L ≤ G) (hK : K ≤ Real.sqrt (γ * ℓ) * G) :
    (1 + H * L) * (x + L * K ^ 2) + H ^ 2 * (1 + L ^ 2) ≤
      γ * (x / γ) ^ 2 + (3 * γ + 2 * (γ * ℓ)) * G ^ 8 := by
  have hG₀ := zero_le_one.trans hG
  have hG₂ : 1 ≤ G ^ 2 := one_le_pow₀ hG
  have hG₄ : G ^ 4 ≤ G ^ 8 := pow_le_pow_right₀ hG (by norm_num)
  have hG₅ : G ^ 5 ≤ G ^ 8 := pow_le_pow_right₀ hG (by norm_num)
  have hH' : H ≤ G := hH.trans (mul_le_of_le_one_left hG₀ (Real.sqrt_le_one.mpr hγ₁))
  have hA : 1 + H * L ≤ 2 * G ^ 2 := by
    have h := mul_le_mul hH' hL hL₀ hG₀
    rw [← sq] at h
    linarith only [h, hG₂]
  have hB : 1 + L ^ 2 ≤ 2 * G ^ 2 := by
    linarith only [pow_le_pow_left₀ hL₀ hL 2, hG₂]
  have hHs := pow_le_pow_left₀ hH₀ hH 2
  rw [mul_pow, Real.sq_sqrt hγ.le] at hHs
  have hKs := pow_le_pow_left₀ hK₀ hK 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hγ.le hℓ)] at hKs
  have hx₂ : (1 + H * L) * x ≤ γ * (x / γ) ^ 2 + γ * G ^ 8 := by
    calc
      _ ≤ 2 * G ^ 2 * x := mul_le_mul_of_nonneg_right hA hx
      _ = γ * (2 * G ^ 2 * (x / γ)) := by field_simp
      _ ≤ γ * ((x / γ) ^ 2 + G ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hγ.le
        nlinarith only [sq_nonneg (x / γ - G ^ 2)]
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hG₄ hγ.le) _
  have hK₂ : (1 + H * L) * (L * K ^ 2) ≤ 2 * (γ * ℓ) * G ^ 8 := by
    calc
      _ ≤ (2 * G ^ 2) * (G * (γ * ℓ * G ^ 2)) :=
        mul_le_mul hA (mul_le_mul hL hKs (sq_nonneg _) hG₀) (by positivity) (by positivity)
      _ = 2 * (γ * ℓ) * G ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG₅ (by positivity)
  have hH₂ : H ^ 2 * (1 + L ^ 2) ≤ 2 * γ * G ^ 8 := by
    calc
      _ ≤ (γ * G ^ 2) * (2 * G ^ 2) := mul_le_mul hHs hB (by positivity) (by positivity)
      _ = 2 * γ * G ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG₄ (by positivity)
  rw [mul_add]
  linarith only [hx₂, hK₂, hH₂]

/-- At fixed moment orders, the cutoff defect and the upper-shell gauges
give a response mean of order γ plus γ times the upper block's width. -/
theorem composite_block_response_mean_from_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J X H L K : Ω → ℝ} {γ ℓ C A : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hH₀ : ∀ ω, 0 ≤ H ω) (hL₀ : ∀ ω, 0 ≤ L ω) (hK₀ : ∀ ω, 0 ≤ K ω)
    (hiJ : Integrable J μ)
    (hJ : ∀ᵐ ω ∂μ, J ω ≤ C * ((1 + H ω * L ω) * (X ω + L ω * K ω ^ 2) +
      H ω ^ 2 * (1 + L ω ^ 2)))
    (hX : eLpNorm X 2 μ ≤ ENNReal.ofReal (A * γ))
    (hH : eLpNorm H 8 μ ≤ ENNReal.ofReal (A * Real.sqrt γ))
    (hL : eLpNorm L 8 μ ≤ ENNReal.ofReal A)
    (hK : eLpNorm K 8 μ ≤ ENNReal.ofReal (A * Real.sqrt (γ * ℓ))) :
    (∫ ω, J ω ∂μ) ≤
      C * (γ * A ^ 2 + (3 * γ + 2 * (γ * ℓ)) * (1 + 3 * A) ^ 8) := by
  let D := fun ω => H ω / Real.sqrt γ
  let V := fun ω => K ω / Real.sqrt (γ * ℓ)
  let Y := fun ω => X ω / γ
  let one : Ω → ℝ := fun _ => 1
  let G := one + D + L + V
  have hD₀ (ω) : 0 ≤ D ω := div_nonneg (hH₀ ω) (Real.sqrt_nonneg _)
  have hV₀ (ω) : 0 ≤ V ω := div_nonneg (hK₀ ω) (Real.sqrt_nonneg _)
  have hY₀ (ω) : 0 ≤ Y ω := div_nonneg (hX₀ ω) hγ.le
  have hD : eLpNorm D 8 μ ≤ ENNReal.ofReal A := composite_eLpNorm_div_le (Real.sqrt_pos.mpr hγ) hH
  have hV : eLpNorm V 8 μ ≤ ENNReal.ofReal A :=
    composite_eLpNorm_div_le (Real.sqrt_pos.mpr (mul_pos hγ hℓ)) hK
  have hY : eLpNorm Y 2 μ ≤ ENNReal.ofReal A := composite_eLpNorm_div_le hγ hX
  have hOne : eLpNorm one 8 μ = ENNReal.ofReal 1 := by
    rw [eLpNorm_const 1 (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_one]
  have hG : eLpNorm G 8 μ ≤ ENNReal.ofReal (1 + 3 * A) := by
    calc
      _ ≤ ((ENNReal.ofReal 1 + ENNReal.ofReal A) + ENNReal.ofReal A) + ENNReal.ofReal A := by
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add
          ((eLpNorm_add_le (by norm_num)).trans (add_le_add
            ((eLpNorm_add_le (by norm_num)).trans (add_le_add hOne.le hD)) hL)) hV)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) hA, ← ENNReal.ofReal_add (by positivity) hA,
          ← ENNReal.ofReal_add (by positivity) hA]
        congr 1
        ring
  have hG₁ (ω : Ω) : 1 ≤ G ω := by
    change 1 ≤ 1 + D ω + L ω + V ω
    linarith only [hD₀ ω, hL₀ ω, hV₀ ω]
  obtain ⟨hiY, hYi⟩ := composite_moment_power_integral hY₀ hA (n := 2) (by norm_num) (by simpa using hY)
  obtain ⟨hiG, hGi⟩ := composite_moment_power_integral (fun ω => zero_le_one.trans (hG₁ ω))
    (A := 1 + 3 * A) (by positivity) (n := 8) (by norm_num) (by simpa using hG)
  let coef := 3 * γ + 2 * (γ * ℓ)
  have hcoef : 0 ≤ coef := by dsimp only [coef]; positivity
  have hi := ((hiY.const_mul γ).add (hiG.const_mul coef)).const_mul C
  have hpoint : ∀ᵐ ω ∂μ, J ω ≤ C * (γ * Y ω ^ 2 + coef * G ω ^ 8) := by
    filter_upwards [hJ] with ω hw
    refine hw.trans (mul_le_mul_of_nonneg_left
      (mean_response_polynomial hγ hγ₁ hℓ.le (hX₀ ω) (hH₀ ω) (hL₀ ω) (hK₀ ω) (hG₁ ω) ?_ ?_ ?_) hC)
    · rw [mul_comm, ← div_le_iff₀ (Real.sqrt_pos.mpr hγ)]
      change D ω ≤ 1 + D ω + L ω + V ω
      linarith only [hL₀ ω, hV₀ ω]
    · change L ω ≤ 1 + D ω + L ω + V ω
      linarith only [hD₀ ω, hV₀ ω]
    · rw [mul_comm, ← div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hγ hℓ))]
      change V ω ≤ 1 + D ω + L ω + V ω
      linarith only [hD₀ ω, hL₀ ω]
  refine (integral_mono_ae hiJ hi hpoint).trans ?_
  rw [integral_const_mul]
  change C * (∫ ω, γ * Y ω ^ 2 + coef * G ω ^ 8 ∂μ) ≤ _
  rw [integral_add (hiY.const_mul γ) (hiG.const_mul coef), integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hYi hγ.le) (mul_le_mul_of_nonneg_left hGi hcoef)) hC

end SpontaneousStochasticity.Composite
