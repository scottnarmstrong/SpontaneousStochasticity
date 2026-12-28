module

public import SpontaneousStochasticity.FractionalNecas.UnitEstimate
public import SpontaneousStochasticity.FractionalNecas.CubeDual

/-! # Fractional Nečas on arbitrary open cubes This is the normalized L² consequence of (C.7) in the
paper of Armstrong, Bou-Rabee and Kuusi used by the fixed-cutoff and radial comparisons at p = 2 and
s = 1/8. -/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

private theorem necas_unit_pullback_l2_eq {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (u : H10Function (openCube z r)) (U : H10Function (openCubeSet (originCube d 0)))
    (hU : ∀ x, U.toH1Function x = r⁻¹ * u.toH1Function (necasCubeAffine z r x)) :
    eLpNorm U.toH1Function.toFun 2 (normalizedCubeMeasure (originCube d 0)) =
      (ENNReal.ofReal r)⁻¹ * eLpNorm u.toH1Function.toFun 2 (necasCubeMeasure z r) := by
  have hu : MemLp u.toH1Function.toFun 2 (necasCubeMeasure z r) := by
    rw [necas_cube_measure_eq_restrict z hr]
    exact u.toH1Function.memL2.smul_measure ENNReal.ofReal_ne_top
  have heq : U.toH1Function.toFun = r⁻¹ • (u.toH1Function.toFun ∘ necasCubeAffine z r) :=
    funext hU
  rw [heq, eLpNorm_const_smul,
    eLpNorm_comp_measurePreserving hu.aestronglyMeasurable (necas_cube_affine_measurePreserving z r),
    Real.enorm_eq_ofReal (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr]

/-- At p = 2 and s = 1/8, ABK (C.7) bounds the normalized L² norm of a
zero-trace function by its mean-free fractional negative gradient norm.
The same dimensional constant works for the full dual. -/
theorem exists_necas_openCube_l2_le_gradient_dual (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ u : H10Function (openCube z r),
        (ENNReal.ofReal r) ^ (-(7 / 8 : ℝ)) *
            eLpNorm u.toH1Function.toFun 2 (necasCubeMeasure z r) ≤
          C * necasCubeMeanFreeDualENorm necasOrder z r u.toH1Function.grad ∧
        (ENNReal.ofReal r) ^ (-(7 / 8 : ℝ)) *
            eLpNorm u.toH1Function.toFun 2 (necasCubeMeasure z r) ≤
          C * necasCubeFullDualENorm necasOrder z r u.toH1Function.grad := by
  obtain ⟨C, hC, hfin, hnecas⟩ := exists_necas_unit_l2_le_meanFree_dual d
  refine ⟨C, hC, hfin, fun z r hr u => ?_⟩
  obtain ⟨U, hU, hgrad⟩ := exists_necas_unit_gradient_pullback z hr u
  have h := hnecas U
  rw [necas_unit_pullback_l2_eq z hr u U hU, funext hgrad] at h
  let rE := ENNReal.ofReal r
  have he : rE ^ (-(7 / 8 : ℝ)) = rE ^ necasOrder.1 * rE⁻¹ := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]
    congr 1
    norm_num [necasOrder]
  have hmain : rE ^ (-(7 / 8 : ℝ)) *
      eLpNorm u.toH1Function.toFun 2 (necasCubeMeasure z r) ≤
      C * necasCubeMeanFreeDualENorm necasOrder z r u.toH1Function.grad := by
    unfold necasCubeMeanFreeDualENorm
    rw [he, mul_assoc, mul_left_comm C]
    exact mul_le_mul_right h _
  exact ⟨hmain, hmain.trans (mul_le_mul_right (necas_cube_meanFree_le_full _ _ _ _) _)⟩

/-- The same estimate in the normalization of the radial comparison, with
inverse side length on the left and the factor r^(-1/8) on the right. -/
theorem exists_necas_openCube_inv_mul_l2_le_gradient_dual (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ u : H10Function (openCube z r),
        (ENNReal.ofReal r)⁻¹ * eLpNorm u.toH1Function.toFun 2 (necasCubeMeasure z r) ≤
          C * ((ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) *
            necasCubeMeanFreeDualENorm necasOrder z r u.toH1Function.grad) := by
  obtain ⟨C, hC, hfin, hnecas⟩ := exists_necas_openCube_l2_le_gradient_dual d
  refine ⟨C, hC, hfin, fun z r hr u => ?_⟩
  let rE := ENNReal.ofReal r
  have h := mul_le_mul_right (hnecas z r hr u).1 (rE ^ (-(1 / 8 : ℝ)))
  rw [← mul_assoc, ← ENNReal.rpow_add _ _
     (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    show -(1 / 8 : ℝ) + -(7 / 8 : ℝ) = -1 by norm_num,
    ENNReal.rpow_neg_one, mul_left_comm _ C] at h
  exact h

end SpontaneousStochasticity.FractionalNecas
