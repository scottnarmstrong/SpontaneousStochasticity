module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar estimates for the mean defect

Here `b` and `r` are the two scalar blocks after expectation, and `s`
is the effective scalar. The response is written in the normalization that
is twice the mean response.
-/

public section

namespace SpontaneousStochasticity.Grad

/-- Scalar decomposition of twice the mean response. -/
theorem meanResponse_scalar_decomposition {b r s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    b / t + t * r - 2 = (b - s) / t + t * (r - 1 / s) + (s - t)^2 / (t * s) := by
  field_simp
  ring

/-- Changing the reference scalar from `t` to `s` costs at most a factor of
two for the diagonal block gaps when twice the response at `t` is at most
one half. -/
theorem meanResponse_small_scalar {b r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hb : s ≤ b) (hr : 1 / s ≤ r) (hsmall : b / t + t * r - 2 ≤ 1 / 2) :
    t / 2 ≤ s ∧ s ≤ 2 * t ∧ (b / s + s * r - 2) / 2 ≤ b / t + t * r - 2 := by
  rw [meanResponse_scalar_decomposition hs ht] at hsmall
  have hb₀ : 0 ≤ (b - s) / t := div_nonneg (sub_nonneg.mpr hb) ht.le
  have hr₀ : 0 ≤ t * (r - 1 / s) := mul_nonneg ht.le (sub_nonneg.mpr hr)
  have hmis₀ : 0 ≤ (s - t)^2 / (t * s) := div_nonneg (sq_nonneg _) (mul_nonneg ht.le hs.le)
  have hmis : (s - t)^2 / (t * s) ≤ 1 / 2 := by linarith only [hsmall, hb₀, hr₀]
  have hsign : (s - t / 2) * (s - 2 * t) ≤ 0 := by
    have h := (div_le_iff₀ (mul_pos ht hs)).mp hmis
    nlinarith only [h]
  have hlow : t / 2 ≤ s := by
    by_contra! h
    have h₁ : s - t / 2 < 0 := sub_neg.mpr h
    have h₂ : s - 2 * t < 0 := sub_neg.mpr (by linarith only [h, ht])
    exact (not_lt_of_ge hsign) (mul_pos_of_neg_of_neg h₁ h₂)
  have hhigh : s ≤ 2 * t := by
    by_contra! h
    have h₁ : 0 < s - t / 2 := sub_pos.mpr (by linarith only [h, ht])
    have h₂ : 0 < s - 2 * t := sub_pos.mpr h
    exact (not_lt_of_ge hsign) (mul_pos h₁ h₂)
  refine ⟨hlow, hhigh, ?_⟩
  have h₁ : (b - s) / s ≤ 2 * ((b - s) / t) := by
    have hrec : 1 / s ≤ 2 / t := by
      apply (div_le_div_iff₀ hs ht).mpr
      linarith only [hlow]
    convert mul_le_mul_of_nonneg_right hrec (sub_nonneg.mpr hb) using 1 <;> ring
  have h₂ : s * (r - 1 / s) ≤ 2 * (t * (r - 1 / s)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhigh (sub_nonneg.mpr hr)
  rw [meanResponse_scalar_decomposition hs hs, meanResponse_scalar_decomposition hs ht]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
  linarith only [h₁, h₂, hmis₀]

end SpontaneousStochasticity.Grad
