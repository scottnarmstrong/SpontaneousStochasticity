module

public import Homogenization.Book.Ch02.Theorems.CoarseGrainingEstimates
public import Homogenization.Ambient.ScalarMatrix
public import Homogenization.Book.Ch02.HomogenizationError
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-!
# Energy of the affine Dirichlet solution

The zero-trace correction is a test function in the weak equation.
The mean-flux estimate (ABK (2.19)) then bounds the energy by the
coarse quadratic form evaluated at the boundary slope.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book.Ch02 MeasureTheory

variable {d : ℕ}

private theorem energy_eq_slope_dot_flux (U : Domain d) (a : CoeffOn U)
    (u : Solution U a) {lam Lam : ℝ} (ha : IsEllipticFieldOn lam Lam U a.toCoeffField)
    (e : Vec d) (w : H10Function U)
    (hw : ∀ x, u.toH1.grad x = e + w.toH1Function.grad x) :
    variationEnergyValue U a u = vecDot e (averageFlux U a u) := by
  let G := fun x => matVecMul (a.toCoeffField x) (u.toH1.grad x)
  have hG : MemVectorL2 U G :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha u.toH1.grad_memVectorL2
  have hwtest : (∫ x in (U : Set (Vec d)), vecDot (G x) (w.toH1Function.grad x)) = 0 :=
    u.isHarmonic.2 w
  have hsplit : variationEnergyIntegrand U a u =
      fun x => vecDot (G x) e + vecDot (G x) (w.toH1Function.grad x) := by
    funext x
    rw [variationEnergyIntegrand, ← vecDot_matVecMul_self_eq_symmPart, vecDot_comm]
    change vecDot (G x) (u.toH1.grad x) = _
    rw [hw x, vecDot_add_right]
  rw [variationEnergyValue, hsplit]
  change ((volume (U : Set (Vec d))).toReal⁻¹ *
    ∫ x in (U : Set (Vec d)), (vecDot (G x) e + vecDot (G x) (w.toH1Function.grad x))) = _
  rw [integral_add
    (by
      change IntegrableOn (fun x => vecDot (G x) e) (U : Set (Vec d))
      simpa only [vecDot_comm] using
        CorrectionFieldData.integrableOn_vecDot_const_left_of_memVectorL2 e hG)
    (integrableOn_vecDot_of_memVectorL2 hG w.toH1Function.grad_memVectorL2),
    hwtest, add_zero]
  change volumeAverage U (fun x => vecDot (G x) e) = _
  rw [volumeAverage_vecDot_right G e
    (CorrectionFieldData.integrableOn_coord_of_memVectorL2 hG), vecDot_comm]
  rfl

/-- An affine-trace harmonic solution has energy at most the coarse
quadratic form at its boundary slope. -/
theorem affine_dirichlet_energy_le_bCoarse (U : Domain d) (a : CoeffOn U)
    (u : Solution U a) {lam Lam : ℝ} (ha : IsEllipticFieldOn lam Lam U a.toCoeffField)
    (e : Vec d) (w : H10Function U)
    (hw : ∀ x, u.toH1.grad x = e + w.toH1Function.grad x) :
    variationEnergyValue U a u ≤ vecDot e (matVecMul (bCoarse U a) e) := by
  let B := bCoarse U a
  let q := averageFlux U a u
  let p := matVecMul B⁻¹ q
  have hB := bCoarse_posDef U a
  have hBsymm : B.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hB.1
  have hBnonneg (x : Vec d) : 0 ≤ vecDot x (matVecMul B x) := by
    simpa [dotProduct, Matrix.mulVec, vecDot, matVecMul] using hB.posSemidef.dotProduct_mulVec_nonneg x
  have hp : matVecMul B p = q := by
    change matVecMul B (matVecMul B⁻¹ q) = q
    rw [matVecMul_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (A := B)).mp hB.isUnit),
      matVecMul_one]
  have henergy := energy_eq_slope_dot_flux U a u ha e w hw
  change variationEnergyValue U a u = vecDot e q at henergy
  have hflux := (responseCoarseGrainingEstimatesTheory U a).average_flux_energy u
  change (1 / 2 : ℝ) * vecDot q p ≤ (1 / 2 : ℝ) * variationEnergyValue U a u at hflux
  have hcs := sq_vecDot_matVecMul_le_of_isSymm_of_nonneg hBsymm hBnonneg e p
  rw [hp, vecDot_comm p q] at hcs
  have hmul := mul_le_mul_of_nonneg_left
    (show vecDot q p ≤ vecDot e q by linarith only [hflux, henergy]) (hBnonneg e)
  rw [henergy]
  change vecDot e q ≤ vecDot e (matVecMul B e)
  by_cases he : vecDot e q ≤ 0
  · exact he.trans (hBnonneg e)
  · apply le_of_mul_le_mul_right _ (lt_of_not_ge he)
    simpa only [pow_two] using hcs.trans hmul

/-- The upper bound for the coarse affine energy at the original reference
value, with the numerical coefficients of ABK Lemma 2.6. -/
theorem affine_bCoarse_le_defect {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {s₀ : ℝ} (hs₀ : 0 < s₀) (e : Vec d) :
    let η := Homogenization.Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
    vecDot e (matVecMul (bCoarse (cubeDomain Q) (a.coeffOn Q)) e) ≤
      s₀ * vecNormSq e * (1 + 2 * η ^ 2 + Real.sqrt 2 * η) := by
  let η := Homogenization.Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  let L := LambdaSq Q (1 / 32) (.finite 2) a
  have hB := bCoarse_posDef (cubeDomain Q) (a.coeffOn Q)
  have hq := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hB.posSemidef e
  rw [← matrixNorm_eq_matrixOperatorNorm] at hq
  have hL : coarseBMatrixNorm Q a ≤ L :=
    oneCube_b_le_LambdaSq Q a (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num [MultiscaleExponent.IsAdmissible])
  have hdef := Algsuperdiff.Section3.Provider.ErrorComparison.max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul
    Q a (by norm_num : (0 : ℝ) < 1 / 32) hs₀
  have hscaled : s₀⁻¹ * L ≤ 1 + 2 * η ^ 2 + Real.sqrt 2 * η :=
    (le_max_left _ _).trans hdef
  have hLη : L ≤ s₀ * (1 + 2 * η ^ 2 + Real.sqrt 2 * η) := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hs₀.ne', one_mul] using
      mul_le_mul_of_nonneg_left hscaled hs₀.le
  calc
    _ ≤ coarseBMatrixNorm Q a * vecNormSq e := hq
    _ ≤ L * vecNormSq e := mul_le_mul_of_nonneg_right hL (vecNormSq_nonneg _)
    _ ≤ (s₀ * (1 + 2 * η ^ 2 + Real.sqrt 2 * η)) * vecNormSq e :=
      mul_le_mul_of_nonneg_right hLη (vecNormSq_nonneg _)
    _ = _ := by ring

end SpontaneousStochasticity.Affine
