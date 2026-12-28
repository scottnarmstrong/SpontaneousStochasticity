module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The geometric series and numerical margin for the corrector estimate -/

public section

namespace SpontaneousStochasticity.Cellpair

/-- Summation over the strict scales below `m`, indexed by depth minus one. -/
theorem hasSum_triadic_strict_scales (m : ℤ) {b : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℕ => (3 : ℝ) ^ (((m : ℝ) - ((n : ℝ) + 1)) * b))
      ((3 : ℝ) ^ ((m : ℝ) * b) / ((3 : ℝ) ^ b - 1)) := by
  let t := (3 : ℝ) ^ b
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) hb
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr ht0.le) hinv).mul_left
    ((3 : ℝ) ^ ((m : ℝ) * b) / t)
  convert h using 1
  · funext n
    rw [show ((m : ℝ) - ((n : ℝ) + 1)) * b =
      ((m : ℝ) * b - b) - b * (n : ℝ) by ring]
    rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_mul_natCast (by norm_num)]
    simp only [t, inv_pow, div_eq_mul_inv]
  · have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'
    have hden : 1 - t⁻¹ ≠ 0 := (sub_pos.mpr hinv).ne'
    change (3 : ℝ) ^ ((m : ℝ) * b) / (t - 1) =
      (3 : ℝ) ^ ((m : ℝ) * b) / t * (1 - t⁻¹)⁻¹
    field_simp [ht0.ne', ht1, hden]

/-- The factor left by the sharp Poincaré constant and the worst admissible
geometric ratio is strictly below one. -/
theorem triadic_corrector_geometric_factor_lt_one :
    (3 : ℝ) / (Real.pi * ((3 : ℝ) ^ (3 / 4 : ℝ) - 1)) < 1 := by
  have htwo : (2 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) := by
    apply (Real.rpow_lt_rpow_iff (by norm_num) (by positivity)
      (by norm_num : (0 : ℝ) < 4)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hden : 1 < (3 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith only [htwo]
  rw [div_lt_iff₀ (mul_pos Real.pi_pos (zero_lt_one.trans hden)), one_mul]
  exact Real.pi_gt_three.trans (lt_mul_of_one_lt_right Real.pi_pos hden)

end SpontaneousStochasticity.Cellpair
