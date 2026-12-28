module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometric summation of errors along a sequence of transition expectations. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

/-- Each increment costs a fixed error and an error decaying geometrically.
The latter contributes at most four times its initial budget. -/
theorem telescope (u : ℕ → ℝ) (a b y e : ℝ) (hb : 0 ≤ b) (J : ℕ)
    (step : ∀ i < J, |u (i + 1) - u i| ≤ a + b * (3 / 4 : ℝ) ^ i)
    (last : |y - u J| ≤ e) :
    |y - u 0| ≤ e + J * a + 4 * b := by
  have aux : ∀ n ≤ J, |u n - u 0| ≤ n * a + 4 * b * (1 - (3 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h := abs_add_le (u (n + 1) - u n) (u n - u 0)
      rw [sub_add_sub_cancel] at h
      push_cast
      rw [pow_succ]
      linarith [step n hn, ih (Nat.le_of_succ_le hn)]
  have h := abs_add_le (y - u J) (u J - u 0)
  rw [sub_add_sub_cancel] at h
  have hp : 0 ≤ 4 * b * (3 / 4 : ℝ) ^ J := by positivity
  linarith [aux J le_rfl]

end SpontaneousStochasticity.Sharp.Dyadic
