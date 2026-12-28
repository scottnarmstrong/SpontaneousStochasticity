module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The order of the depth and admission threshold choices -/

public section

namespace SpontaneousStochasticity.Defect

private theorem fc_exists_positive_depth {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ k : ℕ, 1 ≤ k ∧ C * (3 : ℝ) ^ (-b * (k : ℝ)) ≤ 1 / 6 := by
  let a := (3 : ℝ) ^ (-b)
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 6)
    (show 0 < C + 1 by linarith)) ha1
  refine ⟨k + 1, Nat.le_add_left _ _, ?_⟩
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  change C * a ^ (k + 1) ≤ 1 / 6
  have hpow : a ^ (k + 1) ≤ a ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ha _) ha1.le
  calc
    _ ≤ C * a ^ k := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ (C + 1) * a ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha _)
    _ ≤ _ := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).mp hk.le

/-- Three bounds for the choice of depths. The coefficient depending on
the smoothing depth is fixed before the variance depth and the admission threshold. -/
theorem finiteCutoff_choose_depths {d : ℕ} (hd : 0 < d) {M C₂ : ℝ} (hM : 0 ≤ M)
    (hC₂ : 0 ≤ C₂) (C₁' : ℕ → ℝ) (hC₁' : ∀ k, 0 ≤ C₁' k) :
    ∃ kₛ : ℕ, 1 ≤ kₛ ∧ C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ)) ≤ 1 / 6 ∧
      ∃ kᵥ : ℕ, 1 ≤ kᵥ ∧ C₁' kₛ * ((3 : ℝ) ^ (-(d : ℝ) * (kᵥ : ℝ)) * M) ≤ 1 / 6 ∧
        ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ C₁' kₛ * c ≤ 1 / 6 := by
  obtain ⟨kₛ, hkₛ, hs⟩ := fc_exists_positive_depth (by norm_num : (0 : ℝ) < 7 / 4) hC₂
  obtain ⟨kᵥ, hkᵥ, hv⟩ := fc_exists_positive_depth (by exact_mod_cast hd : (0 : ℝ) < d)
    (mul_nonneg (hC₁' kₛ) hM)
  let c := min (1 / 4 : ℝ) ((1 / 6) / (C₁' kₛ + 1))
  have hden : 0 < C₁' kₛ + 1 := by linarith only [hC₁' kₛ]
  refine ⟨kₛ, hkₛ, hs, kᵥ, hkᵥ, ?_, c, lt_min (by norm_num) (div_pos (by norm_num) hden),
    min_le_left _ _, ?_⟩
  · convert hv using 1
    ring
  · have hc : c ≤ (1 / 6) / (C₁' kₛ + 1) := min_le_right _ _
    have hcn : 0 ≤ c := le_min (by norm_num) (div_nonneg (by norm_num) hden.le)
    have hsmall := (le_div_iff₀ hden).mp hc
    nlinarith only [hsmall, hcn]

/-- Absorbing the subadditivity difference gives the coefficient `(C + 1 / 2) / (C + 1)`. -/
theorem finiteCutoff_absorb_defect_difference {C X Y Xprev E : ℝ} (hC : 0 ≤ C)
    (hmono : X ≤ Xprev)
    (h : Xprev ≤ C * (Y - X) + (1 / 2) * Y + E) :
    0 < (C + 1 / 2) / (C + 1) ∧ (C + 1 / 2) / (C + 1) < 1 ∧
      X ≤ ((C + 1 / 2) / (C + 1)) * Y + E / (C + 1) := by
  have hp : 0 < C + 1 := by linarith only [hC]
  refine ⟨div_pos (by linarith only [hC]) hp, (div_lt_one hp).mpr (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, ← add_div]
  exact (le_div_iff₀ hp).mpr (by nlinarith only [hmono.trans h])

end SpontaneousStochasticity.Defect
