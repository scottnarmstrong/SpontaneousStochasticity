module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The change of geometric moment from order one to order two -/

public section

namespace SpontaneousStochasticity.Defect

/-- For a nonnegative increasing sequence, squaring its average under a geometric
law dominates its second moment under the geometric law with squared ratio. -/
theorem finiteCutoff_geometric_second_moment_le_sq {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hm : Monotone f)
    (h₁ : Summable (fun n => ((1 - a) * a ^ n) * f n))
    (h₂ : Summable (fun n => ((1 - a ^ 2) * (a ^ 2) ^ n) * f n ^ 2)) :
    (∑' n, ((1 - a ^ 2) * (a ^ 2) ^ n) * f n ^ 2) ≤
      (∑' n, ((1 - a) * a ^ n) * f n) ^ 2 := by
  let w (n : ℕ) := (1 - a) * a ^ n
  let T (k : ℕ) := ∑' n, w (n + k) * f (n + k)
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (sub_nonneg.mpr ha1.le) (pow_nonneg ha _)
  have hsum (k : ℕ) : Summable (fun n => w (n + k) * f (n + k)) :=
    h₁.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hweight (k : ℕ) : (∑' n, w (n + k)) = a ^ k := by
    have h (n : ℕ) : w (n + k) = ((1 - a) * a ^ k) * a ^ n := by
      rw [show w (n + k) = (1 - a) * a ^ (n + k) from rfl, pow_add]
      ring
    simp_rw [h, tsum_mul_left]
    rw [tsum_geometric_of_lt_one ha ha1]
    field_simp [ne_of_gt (sub_pos.mpr ha1)]
  have hT (k : ℕ) : a ^ k * f k ≤ T k := by
    have hws := (summable_geometric_of_lt_one ha ha1).mul_left ((1 - a) * a ^ k)
    have hshift : Summable (fun n => w (n + k)) := by
      convert hws using 1
      ext n
      simp only [w, pow_add]
      ring
    rw [← hweight k, ← tsum_mul_right]
    exact (hshift.mul_right _).tsum_le_tsum (fun n =>
      mul_le_mul_of_nonneg_left (hm (Nat.le_add_left k n)) (hw (n + k))) (hsum k)
  have hsplit (k : ℕ) : T k = w k * f k + T (k + 1) := by
    dsimp only [T]
    rw [(hsum k).tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.add_right_comm _ 1 k, Nat.add_assoc]
  have hstep (k : ℕ) :
      ((1 - a ^ 2) * (a ^ 2) ^ k) * f k ^ 2 + T (k + 1) ^ 2 ≤ T k ^ 2 := by
    have htail : a ^ (k + 1) * f k ≤ T (k + 1) :=
      (mul_le_mul_of_nonneg_left (hm (Nat.le_succ k)) (pow_nonneg ha _)).trans (hT _)
    have hprod := mul_nonneg (mul_nonneg (hw k) (hf k)) (sub_nonneg.mpr htail)
    rw [hsplit k, show (a ^ 2) ^ k = (a ^ k) ^ 2 by rw [← pow_mul, Nat.mul_comm, pow_mul]]
    rw [pow_succ] at hprod
    dsimp only [w] at hprod ⊢
    nlinarith only [hprod]
  have hpartial (k : ℕ) :
      (∑ n ∈ Finset.range k, ((1 - a ^ 2) * (a ^ 2) ^ n) * f n ^ 2) + T k ^ 2 ≤ T 0 ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add (le_refl _) (hstep k)).trans ih
  have hbound (k : ℕ) :
      (∑ n ∈ Finset.range k, ((1 - a ^ 2) * (a ^ 2) ^ n) * f n ^ 2) ≤ T 0 ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hpartial k)
  simpa only [T, w, Nat.add_zero] using
    le_of_tendsto' h₂.hasSum.tendsto_sum_nat hbound

end SpontaneousStochasticity.Defect
