module

public import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Derivative bounds with separate amplitude and variation -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization

noncomputable section

variable {d : ℕ}

/-- A derivative budget on a larger length implies the corresponding budget on a smaller length. -/
theorem scaled_bound_of_le {r l C : ℝ} (hr : 0 < r) (hrl : r ≤ l)
    (χ : Vec d → ℝ) (hχ : scaledDerivatives l C χ)
    (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) (x : Vec d) :
    r ^ n * ‖iteratedFDeriv ℝ n χ x‖ ≤ C * (r / l) ^ n := by
  have hl : 0 < l := hr.trans_le hrl
  have he : r ^ n = (r / l) ^ n * l ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hl.ne']
  rw [he, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hχ.2 n hn hn4 x) (pow_nonneg (div_nonneg hr.le hl.le) _)

/-- Multiplication by a bounded cutoff preserves a derivative budget, with the
amplitude contribution at order n reduced by the nth power of the ratio of lengths. -/
theorem cutoff_product_scaled (χ f : Vec d → ℝ) {r l A B M : ℝ}
    (hr : 0 < r) (hrl : r ≤ l) (hA : 1 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hχ : scaledDerivatives l A χ) (hχ0 : ∀ x, |χ x| ≤ 1)
    (hf : scaledDerivatives r M f) (hf0 : ∀ x, |f x| ≤ B)
    (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) (x : Vec d) :
    r ^ n * ‖iteratedFDeriv ℝ n (χ * f) x‖ ≤ 16 * A * (M + B * (r / l) ^ n) := by
  have hl : 0 < l := hr.trans_le hrl
  have ht0 : 0 ≤ r / l := div_nonneg hr.le hl.le
  have ht1 : r / l ≤ 1 := (div_le_one hl).mpr hrl
  have hχall (i : ℕ) (hi : i ≤ 4) :
      r ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ A * (r / l) ^ i := by
    cases i with
    | zero =>
      simpa using (hχ0 x).trans hA
    | succ i => exact scaled_bound_of_le hr hrl χ hχ _ (by omega) hi x
  have hmain := norm_iteratedFDeriv_mul_le hχ.1 hf.1 x (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  change ‖iteratedFDeriv ℝ n (χ * f) x‖ ≤ _ at hmain
  calc
    _ ≤ r ^ n * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (n-i) f x‖) :=
      mul_le_mul_of_nonneg_left hmain (pow_nonneg hr.le _)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (r ^ i * ‖iteratedFDeriv ℝ i χ x‖) *
        (r ^ (n-i) * ‖iteratedFDeriv ℝ (n-i) f x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hei : r ^ n = r ^ i * r ^ (n-i) := by
        rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]
      rw [hei]
      ring
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A * (M + B * (r/l)^n)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using hi
      have hchi := hχall i (hin.trans hn4)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      by_cases he : i = n
      · subst i
        rw [Nat.sub_self, pow_zero, one_mul, norm_iteratedFDeriv_zero]
        change (r ^ n * ‖iteratedFDeriv ℝ n χ x‖) * |f x| ≤ _
        calc
          _ ≤ (A * (r/l)^n) * B := mul_le_mul hchi (hf0 x) (abs_nonneg _) (by positivity)
          _ ≤ A * (M + B * (r/l)^n) := by
            nlinarith [mul_nonneg (show 0 ≤ A by linarith) hM]
      · have hfi := hf.2 (n-i) (by omega) (by omega : n-i ≤ 4) x
        have hchip : r ^ i * ‖iteratedFDeriv ℝ i χ x‖ ≤ A :=
          hchi.trans (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) (show 0 ≤ A by linarith))
        calc
          _ ≤ A * M := mul_le_mul hchip hfi (by positivity) (by linarith)
          _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ A by linarith) (mul_nonneg hB (pow_nonneg ht0 n))]
    _ = (2 : ℝ)^n * (A * (M + B * (r/l)^n)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have hpow : (2 : ℝ)^n ≤ 16 := by
        calc
          _ ≤ (2 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hn4
          _ = 16 := by norm_num
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (show 0 ≤ A by linarith) (add_nonneg hM (mul_nonneg hB (pow_nonneg ht0 n))))

end
end SpontaneousStochasticity.Sharp.Heat
