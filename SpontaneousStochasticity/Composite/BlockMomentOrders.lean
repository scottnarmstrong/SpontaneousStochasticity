module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # Moment orders for the maximum over the base tiles -/

public section

namespace SpontaneousStochasticity.Composite

/-- The block height and its derivative scale satisfy the bounds needed
for the shell estimates, uniformly in the source parameter c₁. -/
theorem composite_block_height_bounds {γ c₁ : ℝ} (hg : 0 < γ) (hg₁ : γ ≤ 1)
    (hc₁ : c₁ ≤ 1) (h : ℕ) (hh : (h : ℝ) ≤ c₁ / Real.sqrt γ) :
    γ * (h : ℝ) ≤ c₁ * Real.sqrt γ ∧ (h : ℝ) ≤ γ⁻¹ ∧
      (h : ℝ) * Real.sqrt γ ≤ 1 := by
  have hs := Real.sqrt_pos.mpr hg
  have hs₁ : Real.sqrt γ ≤ 1 := (Real.sqrt_le_one).mpr hg₁
  have hh' := (le_div_iff₀ hs).mp hh
  have hγ : γ * (h : ℝ) = ((h : ℝ) * Real.sqrt γ) * Real.sqrt γ := by
    rw [mul_assoc, ← sq, Real.sq_sqrt hg.le, mul_comm]
  have hγh : γ * (h : ℝ) ≤ c₁ * Real.sqrt γ := by
    rw [hγ]
    exact mul_le_mul_of_nonneg_right hh' hs.le
  refine ⟨hγh, ?_, hh'.trans hc₁⟩
  rw [← one_div, le_div_iff₀ hg, mul_comm]
  exact hγh.trans ((mul_le_mul_of_nonneg_right hc₁ hs.le).trans (by simpa only [one_mul] using hs₁))

/-- The logarithmic increase in moment order due to the tile count
preserves the claimed powers of p. -/
theorem composite_block_moment_order_bounds (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {γ p q : ℝ} (_hg : 0 < γ) (_hg₁ : γ ≤ 1) (_hp : 1 ≤ p)
      (_hq₀ : 0 ≤ q) (h : ℕ), 1 ≤ h → (h : ℝ) * Real.sqrt γ ≤ 1 →
      q ≤ 12 * (p + (d : ℝ) * (h : ℝ) * Real.log 3) →
        q * γ * (h : ℝ) ≤ B * p ∧ q * γ ≤ B * p ∧
          ∀ a : ℝ, 0 ≤ a → a ≤ 4 → Real.exp (-c / γ) * q ^ a ≤ B * p ^ a := by
  let D := 12 * (1 + (d : ℝ) * Real.log 3)
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD : 1 ≤ D := by dsimp only [D]; nlinarith [show 0 ≤ (d : ℝ) * Real.log 3 by positivity]
  let B := max D (D ^ 4 * (2 / c ^ 2))
  refine ⟨B, hD.trans (le_max_left _ _), ?_⟩
  intro γ p q hg hg₁ hp hq₀ h hh hhs hq
  have hs := Real.sqrt_pos.mpr hg
  have hs₁ := Real.sqrt_le_one.mpr hg₁
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hqs : q * Real.sqrt γ ≤ D * p := by
    calc
      _ ≤ (12 * (p + (d : ℝ) * (h : ℝ) * Real.log 3)) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right hq hs.le
      _ = 12 * (p * Real.sqrt γ + ((d : ℝ) * Real.log 3) * ((h : ℝ) * Real.sqrt γ)) := by ring
      _ ≤ 12 * (p * 1 + ((d : ℝ) * Real.log 3) * p) := by
        gcongr
        exact hhs.trans hp
      _ = D * p := by dsimp only [D]; ring
  have hprod : q * γ * (h : ℝ) ≤ D * p := by
    have he : q * γ * (h : ℝ) = (q * Real.sqrt γ) * ((h : ℝ) * Real.sqrt γ) := by
      calc
        _ = q * (Real.sqrt γ ^ 2) * (h : ℝ) := by rw [Real.sq_sqrt hg.le]
        _ = _ := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hhs (mul_nonneg hq₀ hs.le)).trans
      (by rw [mul_one]; exact hqs)
  have hDB : D * p ≤ B * p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp₀
  refine ⟨hprod.trans hDB, ?_, ?_⟩
  · exact (le_mul_of_one_le_right (mul_nonneg hq₀ hg.le) hh₁).trans (hprod.trans hDB)
  intro a ha ha₄
  have hexp : Real.exp (-c / γ) ≤ 2 * γ ^ 2 / c ^ 2 := by
    have h := Real.pow_div_factorial_le_exp (c / γ) (div_nonneg hc.le hg.le) 2
    norm_num [div_pow] at h
    rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * γ ^ 2 / c ^ 2 by positivity)
    have he : (2 * γ ^ 2 / c ^ 2) * (c ^ 2 / γ ^ 2 / 2) = 1 := by
      field_simp
    rw [he] at hh
    simpa only [mul_comm] using hh
  have hqa : q ^ a ≤ (D * p) ^ a * (Real.sqrt γ)⁻¹ ^ (4 : ℝ) := by
    have hq' := (le_div_iff₀ hs).mpr hqs
    rw [div_eq_mul_inv] at hq'
    calc
      _ ≤ (D * p * (Real.sqrt γ)⁻¹) ^ a := Real.rpow_le_rpow hq₀ hq' ha
      _ = (D * p) ^ a * (Real.sqrt γ)⁻¹ ^ a :=
        Real.mul_rpow (mul_nonneg (zero_le_one.trans hD) hp₀) (inv_nonneg.mpr hs.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ hs |>.mpr hs₁) ha₄)
        (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hD) hp₀) _)
  calc
    _ ≤ (2 * γ ^ 2 / c ^ 2) * ((D * p) ^ a * (Real.sqrt γ)⁻¹ ^ (4 : ℝ)) :=
      mul_le_mul hexp hqa (Real.rpow_nonneg hq₀ _) (by positivity)
    _ = (2 / c ^ 2) * (D ^ a * p ^ a) := by
      rw [show (Real.sqrt γ)⁻¹ ^ (4 : ℝ) = (Real.sqrt γ)⁻¹ ^ (4 : ℕ) from Real.rpow_natCast _ 4, inv_pow, show Real.sqrt γ ^ 4 = γ ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hg.le],
        Real.mul_rpow (zero_le_one.trans hD) hp₀]
      field_simp
    _ ≤ B * p ^ a := by
      have h := Real.rpow_le_rpow_of_exponent_le hD ha₄
      have h : D ^ a ≤ D ^ (4 : ℕ) := h.trans_eq (Real.rpow_natCast D 4)
      rw [← mul_assoc, mul_comm (2 / c ^ 2) (D ^ a)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_max_right _ _))
        (Real.rpow_nonneg hp₀ _)

end SpontaneousStochasticity.Composite
