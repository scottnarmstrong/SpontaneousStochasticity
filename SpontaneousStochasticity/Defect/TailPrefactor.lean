module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Homogenization.Probability.IndependentSums.GammaSigma.Basic

/-! # Absorbing the number of tiles in stretched-exponential bounds -/

public section

namespace SpontaneousStochasticity.Defect

/-- An exponential bound on the number of events can be absorbed into the
stretched-exponential probability bound for each event. -/
theorem finiteCutoff_absorb_geometric_prefactor {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (3 : ℝ) ^ (a * (n : ℝ)) * Real.exp (-c * (3 : ℝ) ^ (b * (n : ℝ))) ≤
      C * Real.exp (-(c / 2) * (3 : ℝ) ^ (b * (n : ℝ))) := by
  let r := a / b
  let C := ((2 * r) / Real.exp 1) ^ r / c ^ r
  have hr : 0 < r := div_pos ha hb
  have hcp : 0 < c ^ r := Real.rpow_pos_of_pos hc _
  refine ⟨C, by dsimp only [C]; positivity, fun n => ?_⟩
  let u := c * (3 : ℝ) ^ (b * (n : ℝ))
  have hu : 0 < u := by dsimp only [u]; positivity
  have hexp : -(c / 2) * (3 : ℝ) ^ (b * (n : ℝ)) = -u / 2 := by dsimp only [u]; ring
  have h3 : 0 ≤ (3 : ℝ) := by norm_num
  have hpower : u ^ r = c ^ r * (3 : ℝ) ^ (a * (n : ℝ)) := by
    dsimp only [u]
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg h3 _), ← Real.rpow_mul h3]
    congr 2
    dsimp only [r]
    field_simp
  have h := Homogenization.IndependentSums.rpow_mul_exp_neg_half_le hr hu
  rw [hpower, mul_assoc] at h
  have h' : (3 : ℝ) ^ (a * (n : ℝ)) * Real.exp (-u / 2) ≤ C := by
    rw [le_div_iff₀ hcp, mul_comm]
    exact h
  rw [hexp]
  rw [show -c * (3 : ℝ) ^ (b * (n : ℝ)) = -u by simp [u, neg_mul]]
  calc
    _ = ((3 : ℝ) ^ (a * (n : ℝ)) * Real.exp (-u / 2)) * Real.exp (-u / 2) := by
      nth_rw 1 [show -u = -u / 2 + -u / 2 by ring]
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le

/-- A bound for the number of depth levels in a cube, suitable for a
count of all tiles down to a fixed depth. -/
theorem finiteCutoff_succ_le_three_pow (n : ℕ) : n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

end SpontaneousStochasticity.Defect
