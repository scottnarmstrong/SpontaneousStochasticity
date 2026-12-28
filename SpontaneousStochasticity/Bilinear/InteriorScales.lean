module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Spatial weights in the interior normalization -/

public section

namespace SpontaneousStochasticity.Bilinear

/-- Convert a power of the cell scale over effective diffusivity into a
bound depending on the maximal scale. This uses the diffusivity lower
bound. -/
theorem bilinear_diffusivity_weight_le {γ α A σ : ℝ} (hA : 0 < A)
    {m M : ℤ} (hm : m ≤ M) (hγα : γ ≤ α)
    (hlo : A * (3 : ℝ) ^ (γ * (m : ℝ)) ≤ σ) :
    σ⁻¹ * (3 : ℝ) ^ (α * (m : ℝ)) ≤ A⁻¹ * (3 : ℝ) ^ ((α - γ) * (M : ℝ)) := by
  have hbase : 0 < (3 : ℝ) ^ (γ * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hmon := inv_anti₀ (mul_pos hA hbase) hlo
  calc
    _ ≤ (A * (3 : ℝ) ^ (γ * (m : ℝ)))⁻¹ * (3 : ℝ) ^ (α * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hmon (Real.rpow_nonneg (by norm_num) _)
    _ = A⁻¹ * (3 : ℝ) ^ ((α - γ) * (m : ℝ)) := by
      rw [mul_inv, mul_assoc, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (sub_nonneg.mpr hγα)))
      (inv_nonneg.mpr hA.le)

/-- The two complementary Hölder spatial weights produce inverse cell side length. -/
theorem bilinear_holder_weights_mul (β : ℝ) (n : ℤ) :
    (3 : ℝ) ^ (-β * (n : ℝ)) * ((3 : ℝ) ^ ((1 - β) * (n : ℝ)))⁻¹ =
      ((3 : ℝ) ^ n)⁻¹ := by
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_intCast,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

end SpontaneousStochasticity.Bilinear
