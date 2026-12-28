module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.Theorems.CoarseObservables
import Homogenization.Book.Ch02.Theorems.BasicVariationalIdentities
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Ambient.MatrixOrderBridge
import Homogenization.CoarseGraining.OriginCubeEllipticRecovery.QuadraticMu
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Base.CGBoundSpecialization

/-! # The constant-viscosity coarse matrix bounds

For a continuous skew part on each cube, specialize the Chapter 2 bounds
using the symmetric part (
u I) and the upper matrix
(
u I+
u^{-1}kappa^tkappa).
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Algsuperdiff.Frozen.Assumptions MeasureTheory

variable {d : ℕ}

private theorem skewCoeff_inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Mat d))⁻¹ = c⁻¹ • (1 : Mat d) := by
  rw [nonsing_inv_smul c hc (by simp)]
  simp

private theorem skewCoeff_matVecMul_one (p : Vec d) : matVecMul (1 : Mat d) p = p := by
  funext i
  simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]

private theorem skewCoeff_symmPart (ν : ℝ) (K : Mat d) (hK : K.transpose = -K) :
    symmPart (ν • (1 : Mat d) + K) = ν • (1 : Mat d) := by
  rw [symmPart_eq_smul_add_transpose]
  change (1 / 2 : ℝ) • ((ν • (1 : Mat d) + K) + (ν • (1 : Mat d) + K).transpose) = _
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hK]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private theorem skewCoeff_skewPart (ν : ℝ) (K : Mat d) (hK : K.transpose = -K) :
    skewPart (ν • (1 : Mat d) + K) = K := by
  rw [skewPart_eq_smul_sub_transpose]
  change (1 / 2 : ℝ) • ((ν • (1 : Mat d) + K) - (ν • (1 : Mat d) + K).transpose) = _
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hK]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private theorem integrableOn_continuous_cube (Q : TriadicCube d) {f : Vec d → ℝ}
    (hf : Continuous f) : IntegrableOn f (openCubeSet Q) volume :=
  (hf.continuousOn.integrableOn_compact
    (isOpenBoundedConvexDomain_openCubeSet Q).isBoundedDomain.isBounded.isCompact_closure).mono_set
    subset_closure

private theorem skewCoeff_average_symmetric_inverse (ν : ℝ) (hν : 0 < ν)
    (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x) (Q : TriadicCube d) :
    let a := skewRegCoeff ν k
    let h := skewRegCoeff_locallyUniformlyElliptic ν hν k hk
    let aQ := (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a h).coeffOn Q
    Ch02.averagedSymmPartInv (Ch02.cubeDomain Q) aQ = ν⁻¹ • (1 : Mat d) := by
  have hvol : (volume (openCubeSet Q)).toReal ≠ 0 := by
    rw [volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  ext i j
  change volumeAverage (openCubeSet Q) (fun x =>
    ((symmPart (ν • (1 : Mat d) + k x))⁻¹ : Mat d) i j) = _
  simp_rw [skewCoeff_symmPart ν (k _) (hk _), skewCoeff_inv_smul_one hν.ne']
  exact volumeAverage_const hvol

private theorem skewCoeff_pointwise_correction (ν : ℝ) (hν : 0 < ν)
    (K : Mat d) (hK : K.transpose = -K) :
    let a := ν • (1 : Mat d) + K
    symmPart a + matTranspose (skewPart a) * (symmPart a)⁻¹ * skewPart a =
      ν • (1 : Mat d) + ν⁻¹ • (matTranspose K * K) := by
  dsimp only
  rw [skewCoeff_symmPart ν K hK, skewCoeff_skewPart ν K hK, skewCoeff_inv_smul_one hν.ne',
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private theorem skewCoeff_average_correction_bound (ν : ℝ) (hν : 0 < ν)
    (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x) (Q : TriadicCube d) :
    let a := skewRegCoeff ν k
    let h := skewRegCoeff_locallyUniformlyElliptic ν hν k hk
    let aQ := (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a h).coeffOn Q
    MatLoewnerLE (Ch02.averagedSymmPartPlusCorrection (Ch02.cubeDomain Q) aQ)
      ((ν + ν⁻¹ * volumeAverage (openCubeSet Q) (fun x => Ch02.matrixOperatorNorm (k x) ^ 2)) • (1 : Mat d)) := by
  let U := openCubeSet Q
  let A (x : Vec d) := ν • (1 : Mat d) + ν⁻¹ • (matTranspose (k x) * k x)
  have hkt : Continuous (fun x => matTranspose (k x)) := k.continuous.matrix_transpose
  have hAcont : Continuous A :=
    continuous_const.add ((hkt.mul k.continuous).const_smul ν⁻¹)
  have hAi (i j : Fin d) : IntegrableOn (fun x => A x i j) U volume :=
    integrableOn_continuous_cube Q ((continuous_apply j).comp ((continuous_apply i).comp hAcont))
  have hmeas : MeasurableSet U := measurableSet_openCubeSet Q
  have hV : (volume U).toReal ≠ 0 := by
    rw [show U = openCubeSet Q from rfl, volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  dsimp only
  intro p
  have he : Ch02.averagedSymmPartPlusCorrection (Ch02.cubeDomain Q)
      ((Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField (skewRegCoeff ν k)
        (skewRegCoeff_locallyUniformlyElliptic ν hν k hk)).coeffOn Q) = volumeAverageMat U A := by
    ext i j
    change volumeAverage U (fun x => (symmPart (ν • (1 : Mat d) + k x) +
        matTranspose (skewPart (ν • (1 : Mat d) + k x)) * (symmPart (ν • (1 : Mat d) + k x))⁻¹ *
          skewPart (ν • (1 : Mat d) + k x)) i j) = _
    simp only [skewCoeff_pointwise_correction ν hν (k _) (hk _), volumeAverageMat, A]
  rw [he, vecDot_matVecMul_volumeAverageMat hAi,
    Algsuperdiff.Section3.Provider.Base.vecDot_matVecMul_smul_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let g (x : Vec d) := Ch02.matrixOperatorNorm (k x) ^ 2
  have hgi : Integrable g (volumeMeasureOn U) :=
    integrableOn_continuous_cube Q ((ShellField.continuous_matrixOperatorNorm.comp k.continuous).pow 2)
  have hci : Integrable (fun _ : Vec d => ν * vecNormSq p) (volumeMeasureOn U) := integrable_const _
  let f (x : Vec d) := ν * vecNormSq p + (ν⁻¹ * vecNormSq p) * g x
  have hf : Integrable f (volumeMeasureOn U) := hci.add (hgi.const_mul _)
  have hle (x : Vec d) : vecDot p (matVecMul (A x) p) ≤ f x := by
    dsimp only [A]
    rw [add_matVecMul, vecDot_add_right, smul_matVecMul, smul_matVecMul,
      vecDot_smul_right, vecDot_smul_right, skewCoeff_matVecMul_one, ← matVecMul_mul,
      vecDot_matVecMul_transpose]
    change ν * vecNormSq p + ν⁻¹ * vecNormSq (matVecMul (k x) p) ≤ _
    have hh := mul_le_mul_of_nonneg_left
      (Ch02.vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq (k x) p)
      (inv_nonneg.mpr hν.le)
    dsimp only [f, g]
    linarith only [hh]
  have hmono := volumeAverage_le_volumeAverage_of_le_on hmeas
    (integrableOn_vecDot_matVecMul_of_integrableOn_entries hAi p p) hf (fun x _ => hle x)
  refine hmono.trans_eq ?_
  change volumeAverage U ((fun _ => ν * vecNormSq p) + (ν⁻¹ * vecNormSq p) • g) =
    (ν + ν⁻¹ * volumeAverage U g) * vecNormSq p
  have hgi' : Integrable ((ν⁻¹ * vecNormSq p) • g) (volumeMeasureOn U) := hgi.const_mul _
  rw [volumeAverage_add hci hgi', volumeAverage_smul, volumeAverage_const hV]
  ring

/-- The diagonal coarse-block bounds at positive viscosity, on every
triadic cube and for every continuous skew realization. -/
theorem skewCoeff_coarse_diagonal_bounds [NeZero d] (ν : ℝ) (hν : 0 < ν)
    (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x) (Q : TriadicCube d) :
    let A := coarseBlockMatrix (cubeSet Q) (skewRegCoeff ν k).toFun
    MatLoewnerLE A.upperLeft
      ((ν + ν⁻¹ * volumeAverage (openCubeSet Q) (fun x => Ch02.matrixOperatorNorm (k x) ^ 2)) • (1 : Mat d)) ∧
      MatLoewnerLE A.lowerRight (ν⁻¹ • (1 : Mat d)) := by
  let a := skewRegCoeff ν k
  let ha := skewRegCoeff_locallyUniformlyElliptic ν hν k hk
  let U := Ch02.cubeDomain Q
  let aQ := (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha).coeffOn Q
  dsimp only
  rw [Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ha,
    Ch02.coarseBlockMatrix_upperLeft, Ch02.coarseBlockMatrix_lowerRight]
  refine ⟨fun p => (Ch02.bCoarse_le_averagedSymmPartPlusCorrection U aQ p).trans
    (skewCoeff_average_correction_bound ν hν k hk Q p), ?_⟩
  have h := Ch02.harmonicMean_le_sigmaStarCoarse U aQ
  rw [skewCoeff_average_symmetric_inverse ν hν k hk Q, skewCoeff_inv_smul_one (inv_ne_zero hν.ne'), inv_inv] at h
  have hp := matLoewnerLE_inv_of_posDef ((Matrix.PosDef.one : (1 : Mat d).PosDef).smul hν)
    (Ch02.sigmaStarCoarse_posDef U aQ) h
  rwa [skewCoeff_inv_smul_one hν.ne', Ch02.sigmaStarCoarse,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Ch02.sigmaStarInvCoarse_posDef U aQ).isUnit)] at hp

end SpontaneousStochasticity.Grad
