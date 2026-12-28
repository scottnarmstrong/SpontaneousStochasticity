module

public import SpontaneousStochasticity.FractionalNecas.OpenCube
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # L² volume factors between the two oscillation cubes -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas
open scoped ENNReal

/-- The factor for passing a restricted L² estimate from side (3^{k+1}) to
side (3^k) to their volume-normalized norms. -/
theorem radial_one_level_normalized_l2 {d : ℕ} (z : Vec d) (k : ℤ)
    (f g : Vec d → ℝ) (C : ℝ≥0∞)
    (h : eLpNorm f 2 (volume.restrict (openCube z ((3 : ℝ) ^ k))) ≤
      C * eLpNorm g 2 (volume.restrict (openCube z ((3 : ℝ) ^ (k + 1))))) :
    eLpNorm f 2 (necasCubeMeasure z ((3 : ℝ) ^ k)) ≤
      C * (ENNReal.ofReal ((3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) *
        eLpNorm g 2 (necasCubeMeasure z ((3 : ℝ) ^ (k + 1))) := by
  have hr : 0 < (3 : ℝ) ^ k := by positivity
  have hr' : 0 < (3 : ℝ) ^ (k + 1) := by positivity
  have hscale : (((3 : ℝ) ^ k) ^ d)⁻¹ = (3 : ℝ) ^ d * ((((3 : ℝ) ^ (k + 1)) ^ d)⁻¹) := by
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
    field_simp [hr.ne']
  rw [necas_cube_measure_eq_restrict _ hr, necas_cube_measure_eq_restrict _ hr',
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [hscale, ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) d),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  refine (mul_le_mul_right h _).trans_eq ?_
  ac_rfl

/-- The inverse order-(m) side length times the order-(m+3) side length
is exactly 27. -/
theorem radial_cutoff_parent_scale (m : ℤ) :
    (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (m + 3)) = 27 := by
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_mul hr.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    one_mul]
  norm_num

end SpontaneousStochasticity.Radial
