module

public import Homogenization.Book.Ch03.Definitions
public import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingP2
import Homogenization.Book.Ch03.Theorems.DualityPositivePairing
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.WeakSolutions
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.WeakSolutionConstructors
import Homogenization.Deterministic.HomogenizationBlackBoxes.CoarseGrainingL2Response
import Homogenization.Deterministic.HomogenizationBlackBoxes.DualityPositiveBridge.SharpLoss

/-!
# The homogeneous half-exponent comparison

At zero forcing and depth zero, the flux response is controlled by the
full-depth, one-cube defect. The sharp-boundary form of scalar Dirichlet
duality accepts the half exponent directly.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book
open Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ} [NeZero d]

private theorem half_exponent_duality (d : ℕ) [NeZero d] :
    ∃ C : ℝ, ScalarSolutionComparisonDualityEstimateHalfExponentSharpLoss d C := by
  obtain ⟨_, hdir⟩ := exists_discreteConstantCoefficientDirichletBesovFunctionSpacesUniform d
  exact ⟨_,
    (scalarSolutionComparisonGenuineDualityEstimateSharpLoss_of_dirichletBesov_of_coordinateBridgeSharpLoss_of_localizedPairing
      hdir (unitFullDualCoordinateOverlappingBridgeSharpLoss d)
      (Ch03.localizedFluxDefectPositivePairingEstimate_standardOverlap d)).to_halfExponentSharpLoss⟩

private theorem homogeneous_flux_at_endpoint {Q : TriadicCube d} {a : Ch03.CoeffFamily d}
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (w : Ch03.CoarseGrainingComparisonDatum Q a
      (scalarComparator (d := d) hs₀) 0) :
    let A := Ch03.publicCoeffField Q a
    let a₀ := scalarMatrix (d := d) s₀
    localizedFluxDefectNegativeBesovAverageTwo Q (1 / 16) (fluxDefect A a₀ w.u.grad) 0 ≤
      (2 * ZeroTraceDirichletCorrectorData.zeroTraceDirichletCorrectedWeakFluxApexConstant d 1) *
        (16 * Real.sqrt (matNorm a₀) *
          HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) A a₀ *
          Real.sqrt (cubeAverage Q (coefficientEnergyDensity A w.u.grad))) := by
  let t : ℝ := 1 / 16
  let a₀ := scalarComparator (d := d) hs₀
  let A := Ch03.publicCoeffField Q a
  let F := fluxDefect A a₀.matrix w.u.grad
  have hzero : Ch03.ForceBesovRegularity Q t (0 : Vec d → Vec d) :=
    ⟨MeasureTheory.MemLp.zero, cubeBesovPositiveVectorPartialSeminormTwo_zero_bddAbove Q t⟩
  have hQ : Q ∈ descendantsAtDepth Q 0 := by simp
  have h := w.cubeBesovNegativeVectorSeminormTwo_fluxDefect_le_const_mul_coarseFluxResponseRHSBound_descendant
    (R := Q) (by norm_num : 0 < t) (by norm_num : t < 1) hzero hQ
  change cubeBesovNegativeVectorSeminormTwo Q t F ≤ _ at h
  rw [← localizedFluxDefectNegativeBesovAverageTwo_depth_zero_of_nonneg Q t F
    (negativeSeminormTwo_nonneg Q t F)] at h
  rw [coarseFluxResponseRHSBound_eq_coarseGrainingL2FluxDefectBound_zero,
    coarseGrainingL2FluxDefectBound_depth_zero_zero_forcing] at h
  simpa only [F, a₀, t, scalarComparator_matrix, inv_div, div_one] using h

/-- At every positive reference value, the full-depth order 1/16 defect bounds the
gradient error in the scale-normalized negative Besov seminorm at 1/8. -/
theorem exists_scaled_homogeneous_negative_besov_endpoint (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (a : Ch03.CoeffFamily d) (s₀ : ℝ) (hs₀ : 0 < s₀)
      (w : Ch03.CoarseGrainingComparisonDatum Q a
        (scalarComparator (d := d) hs₀) 0),
      let A := Ch03.publicCoeffField Q a
      cubeBesovNegativeVectorSeminormTwo Q (1 / 8) (fun x => s₀ • (w.u.grad x - w.v.grad x)) ≤
        C * Real.sqrt s₀ * HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) A (scalarMatrix s₀) *
          Real.sqrt (cubeAverage Q (coefficientEnergyDensity A w.u.grad)) := by
  obtain ⟨Cdual, hdual⟩ := half_exponent_duality d
  let K := Cdual * (1 + Real.sqrt (sharpBoundaryKernelLoss d (1 / 16))) * (8 : ℝ)^3
  let J := 2 * ZeroTraceDirichletCorrectorData.zeroTraceDirichletCorrectedWeakFluxApexConstant d 1
  let N := 16 * Real.sqrt (d : ℝ)
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg hdual.1 (by positivity)) (by positivity)
  have hJ : 0 ≤ J :=
    mul_nonneg (by norm_num)
      (ZeroTraceDirichletCorrectorData.zeroTraceDirichletCorrectedWeakFluxApexConstant_nonneg
        d 1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨1 + K * J * N, by positivity, ?_⟩
  intro Q a s₀ hs₀ w
  let A := Ch03.publicCoeffField Q a
  let a₀ := scalarMatrix (d := d) s₀
  let E := HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) A a₀
  let S := Real.sqrt (cubeAverage Q (coefficientEnergyDensity A w.u.grad))
  have hF : MemVectorL2 (cubeSet Q) (fluxDefect A a₀ w.u.grad) := by
    simpa only [A, a₀, scalarComparator_matrix] using
      Ch03.publicH1_fluxDefect_memVectorL2_descendant_cubeSet
        (Q := Q) (R := Q) (a := a) (a0 := scalarComparator hs₀)
        (j := 0) w.u (by simp)
  have hw : IsHomogenizationComparisonPairOn (cubeSet Q) A a₀ w.u.grad w.v.grad := by
    simpa only [A, a₀, scalarComparator_matrix, Ch03.publicH1ToCubeSet_grad] using
      w.isHomogenizationComparisonPairOn_publicCoeffField_cubeSet
  have hcompare := solutionComparisonNegativeBesovLhs_le_of_scalarSolutionComparisonDualityEstimateHalfExponentSharpLoss
    hdual Q A s₀ w.u.grad w.v.grad (s := 1 / 8) 0 hs₀
    (by norm_num) (by norm_num) hF hw
  have ht : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
  have hi : (1 / 8 : ℝ)⁻¹ = 8 := by norm_num
  rw [ht, hi] at hcompare
  have hfirst :
      cubeBesovNegativeVectorSeminormTwo Q (1 / 8) (fun x => s₀ • (w.u.grad x - w.v.grad x)) ≤
        solutionComparisonNegativeBesovLhs Q (1 / 8) A a₀ w.u.grad w.v.grad := by
    unfold solutionComparisonNegativeBesovLhs
    have hg : constantGradientComparison a₀ w.u.grad w.v.grad =
        fun x => s₀ • (w.u.grad x - w.v.grad x) := by
      funext x
      simp only [constantGradientComparison, a₀, matVecMul_scalarMatrix]
    rw [hg]
    exact le_add_of_nonneg_right (negativeSeminormTwo_nonneg _ _ _)
  have hE : 0 ≤ E := homogenizationErrorOnCube_infinity_one_nonneg _ _ _ (by norm_num)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hnorm : matNorm a₀ ≤ (d : ℝ) * s₀ := by
    have hm := Ch02.matNorm_le_dim_mul_matrixNorm a₀
    rw [matrixNorm_scalarMatrix hs₀.le] at hm
    exact hm
  have hroot : 16 * Real.sqrt (matNorm a₀) ≤ N * Real.sqrt s₀ := by
    have h := Real.sqrt_le_sqrt hnorm
    rw [Real.sqrt_mul (Nat.cast_nonneg d)] at h
    simpa only [N, mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)
  have hflux := (homogeneous_flux_at_endpoint hs₀ w).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hE) hS) hJ)
  calc
    _ ≤ _ := hfirst
    _ ≤ K * localizedFluxDefectNegativeBesovAverageTwo Q (1 / 16)
        (fluxDefect A a₀ w.u.grad) 0 := hcompare
    _ ≤ K * (J * (N * Real.sqrt s₀ * E * S)) := mul_le_mul_of_nonneg_left hflux hK
    _ = K * J * N * (Real.sqrt s₀ * E * S) := by ring
    _ ≤ (1 + K * J * N) * (Real.sqrt s₀ * E * S) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hE) hS)
    _ = _ := by ring

/-- At reference one, the homogeneous endpoint controls the gradient
difference itself. -/
theorem exists_homogeneous_negative_besov_endpoint (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (a : Ch03.CoeffFamily d)
      (w : Ch03.CoarseGrainingComparisonDatum Q a
        (scalarComparator (d := d) zero_lt_one) 0),
      let A := Ch03.publicCoeffField Q a
      cubeBesovNegativeVectorSeminormTwo Q (1 / 8) (fun x => w.u.grad x - w.v.grad x) ≤
        C * HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) A (scalarMatrix 1) *
          Real.sqrt (cubeAverage Q (coefficientEnergyDensity A w.u.grad)) := by
  obtain ⟨C, hC, h⟩ := exists_scaled_homogeneous_negative_besov_endpoint d
  refine ⟨C, hC, ?_⟩
  intro Q a w
  simpa only [one_smul, Real.sqrt_one, mul_one] using h Q a 1 zero_lt_one w

end SpontaneousStochasticity.Affine
