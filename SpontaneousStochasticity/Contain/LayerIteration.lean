module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Iteration of loss across concentric layers -/

public section

namespace SpontaneousStochasticity.Contain

/-- Iterate the factor (1/5) starting from side (r/2), with side
increment (4A/sqrt{
ulambda}). The final side fits in the original cube. -/
theorem containment_iterate_layer_loss {E : ℝ → ℝ} {r nu lam A : ℝ} (hr : 0 < r)
    (hnu : 0 < nu) (hlam : 0 < lam) (hA : 0 < A) (hmono : MonotoneOn E (Set.Ioc 0 r))
    (hstep : ∀ s, 0 < s → s + 2 * (2 * A / Real.sqrt (nu * lam)) ≤ r →
      E s ≤ E (s + 2 * (2 * A / Real.sqrt (nu * lam))) / 5) :
    let N := ⌊r * Real.sqrt (nu * lam) / (8 * A)⌋₊
    E (r / 2) ≤ (5 : ℝ)⁻¹ ^ N * E r := by
  intro N
  let L := 2 * (2 * A / Real.sqrt (nu * lam))
  let s (n : ℕ) := r / 2 + n * L
  have hroot : 0 < Real.sqrt (nu * lam) := Real.sqrt_pos.2 (mul_pos hnu hlam)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hspos (n : ℕ) : 0 < s n := by dsimp only [s]; positivity
  have hsN : s N ≤ r := by
    have hN : (N : ℝ) ≤ r * Real.sqrt (nu * lam) / (8 * A) :=
      Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hN hL.le
    have heq : r * Real.sqrt (nu * lam) / (8 * A) * L = r / 2 := by
      dsimp only [L]
      field_simp
      ring
    rw [heq] at hmul
    dsimp only [s]
    linarith only [hmul]
  have hsle {n : ℕ} (hn : n ≤ N) : s n ≤ r := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hL.le) _).trans hsN
  have hsstep (n : ℕ) : s n + L = s (n + 1) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    ring
  have hiter (n : ℕ) (hn : n ≤ N) : E (r / 2) ≤ (5 : ℝ)⁻¹ ^ n * E (s n) := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hin := ih (Nat.le_of_succ_le hn)
      have hnext : s n + L ≤ r := by
        rw [hsstep]
        exact hsle hn
      have hout := hstep (s n) (hspos n) hnext
      change E (s n) ≤ E (s n + L) / 5 at hout
      rw [hsstep] at hout
      refine hin.trans ((mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ (5 : ℝ)⁻¹ ^ n)).trans_eq ?_)
      rw [pow_succ]
      ring
  exact (hiter N le_rfl).trans (mul_le_mul_of_nonneg_left
    (hmono ⟨hspos N, hsN⟩ ⟨hr, le_rfl⟩ hsN) (by positivity))

end SpontaneousStochasticity.Contain
