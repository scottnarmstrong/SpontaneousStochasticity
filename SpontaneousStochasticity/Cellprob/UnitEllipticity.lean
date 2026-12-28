module

public import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.HomogenizationError.UnitCubeHomogenizationError
public import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.Lambda.UnitCubeLambda
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.GradientW1Infinity
public import Algsuperdiff.Frozen.Section24.PerturbCoeffOn
public import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse

/-! # Cost and inverse ellipticity on the rescaled unit cell -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Frozen.Section24

private theorem cellUnitCost_le_unitCubeLambda_inv {d : ℕ} [NeZero d]
    (a : CoeffOn (cubeDomain (originCube d 0))) :
    matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain (originCube d 0)) a) ≤
      (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹ := by
  let Q := originCube d 0
  let F := rootPointwiseCoeffFamily Q a
  have he := rootPointwiseCoeffFamily_root_aeeq Q a
  rw [unitCubeLambda_characterization _ _ _ F he]
  have h := oneCube_sigmaStarInv_le_lambdaSq_finite_inv Q F
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) ≤ 2)
  change matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) (F.coeffOn Q)) ≤ _ at h
  rwa [sigmaStarInvCoarse_eq_ofAEEq he] at h

/-- At `s=t=1/4` the exponent in the ABK sensitivity bound is one.
The depth-zero cost is bounded by the perturbed inverse ellipticity. -/
theorem cellUnitCost_perturbation_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0)))
        (h : UnitCubeSkewW2Infinity d),
      let ell := (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹
      let a' := perturbCoeffOn (cubeDomain (originCube d 0)) a h.toLInfSkewMatrixFieldOn 1
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain (originCube d 0)) a') ≤
        6 * (1 + C * h.gradientW1Infinity * ell) * ell := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := lambda_sensitivity_unconditional hd
  refine ⟨C, hC, fun a h => ?_⟩
  intro ell a'
  have hb := hbound a h (1 / 4) (1 / 4) (.finite 2)
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num [MultiscaleExponent.IsAdmissible])
  rw [show (2 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4))) = 1 by norm_num, Real.rpow_eq_pow, Real.rpow_one] at hb
  exact (cellUnitCost_le_unitCubeLambda_inv a').trans hb

/-- The unperturbed inverse ellipticity is controlled by the unit-cell
homogenization error with the same scalar comparator. -/
theorem cellUnit_inverseEllipticity_le_homogenizationError {d : ℕ} [NeZero d]
    (a : CoeffOn (cubeDomain (originCube d 0))) {sigma : ℝ} (hsigma : 0 < sigma) :
    sigma * (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹ ≤
      2 * (d : ℝ) *
        (1 + (unitCubeHomogenizationError (1 / 4) .infinity (.finite 2) a
          (scalarMatrix (d := d) sigma)) ^ 2) := by
  let Q := originCube d 0
  let F := rootPointwiseCoeffFamily Q a
  have he := rootPointwiseCoeffFamily_root_aeeq Q a
  rw [unitCubeLambda_characterization _ _ _ F he,
    unitCubeHomogenizationError_characterization _ _ _ _ _ F he, add_comm 1]
  simpa only [Fintype.card_fin] using
    sigma_mul_lambdaSq_finite_two_inv_le_card_mul_homogenizationError_sq_add_one
      Q F (by norm_num : (0 : ℝ) < 1 / 4) hsigma

end SpontaneousStochasticity.Cellprob
