module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.Theorems.AnnealedSubadditivity.LawCarrierFullBlock
import SpontaneousStochasticity.Grad.CoarseSkewBounds
import SpontaneousStochasticity.Grad.SkewFieldMoments

/-! # Integrability of the doubled coarse blocks

The diagonal Loewner bounds give Frobenius-norm bounds by the positive
scalar multiples of the identity. The Chapter 4 law carrier then
controls the mixed blocks by positivity of the full block.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Homogenization.Book.Ch04 MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem skew_matNorm_smul_one (t : ℝ) (ht : 0 ≤ t) :
    matNorm (t • (1 : Mat d)) = t * matNorm (1 : Mat d) := by
  unfold matNorm matNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private theorem continuous_coarse_matNorm : Continuous (matNorm : Mat d → ℝ) := by
  unfold matNorm matNormSq
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_)))
  exact (continuous_id.matrix_elem i j).pow 2

private theorem skew_coarse_norm_bounds [NeZero d] (ν : ℝ) (hν : 0 < ν)
    (Q : TriadicCube d) (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x) :
    let a := skewRegCoeff ν k
    coarseBBlockNorm Q a.toFun ≤
      (ν + ν⁻¹ * volumeAverage (openCubeSet Q) (fun x => Ch02.matrixOperatorNorm (k x) ^ 2)) *
        matNorm (1 : Mat d) ∧
    coarseSigmaStarInvBlockNorm Q a.toFun ≤ ν⁻¹ * matNorm (1 : Mat d) := by
  let a := skewRegCoeff ν k
  let ha := skewRegCoeff_locallyUniformlyElliptic ν hν k hk
  let U := Ch02.cubeDomain Q
  let aQ := (triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha).coeffOn Q
  let b := ν + ν⁻¹ * volumeAverage (openCubeSet Q) (fun x => Ch02.matrixOperatorNorm (k x) ^ 2)
  have hb : 0 < b := hν.trans_le (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hν.le) (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg (fun _ => sq_nonneg _)))))
  have h := skewCoeff_coarse_diagonal_bounds ν hν k hk Q
  dsimp only at h
  have he := RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ha Q
  rw [he, Ch02.coarseBlockMatrix_upperLeft, Ch02.coarseBlockMatrix_lowerRight] at h
  have hId : (1 : Mat d).PosDef := Matrix.PosDef.one
  have hB := matNorm_le_of_matLoewnerLE_of_posSemidef
    (Ch02.bCoarse_posDef U aQ).posSemidef (hId.smul hb).posSemidef h.1
  have hS := matNorm_le_of_matLoewnerLE_of_posSemidef
    (Ch02.sigmaStarInvCoarse_posDef U aQ).posSemidef (hId.smul (inv_pos.mpr hν)).posSemidef h.2
  rw [skew_matNorm_smul_one b hb.le] at hB
  rw [skew_matNorm_smul_one ν⁻¹ (inv_nonneg.mpr hν.le)] at hS
  dsimp only
  unfold coarseBBlockNorm coarseSigmaStarInvBlockNorm
  rw [he, Ch02.coarseBlockMatrix_upperLeft, Ch02.coarseBlockMatrix_lowerRight]
  exact ⟨hB, hS⟩

/-- All entries of the doubled matrix are integrable under the actual
regular-field law. In particular both diagonal blocks and the mixed block
have finite expectations. -/
theorem integrable_shell_coarseBlocks (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (Q : TriadicCube d) :
    Integrable (coarseFullBlockMatrixAtCube Q) (shellSkewCoeffLaw P ν hκ) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let a (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let μ := shellSkewCoeffLaw P ν hκ
  have ha : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have hC := shellSkewCoeffLaw_carrier ν hν hκ
  have hmB : AEStronglyMeasurable (fun c : RegCoeffField d => coarseBBlockNorm Q c.toFun) μ := by
    apply continuous_coarse_matNorm.comp_aestronglyMeasurable
    exact (AEMeasurable.of_eval (fun i => AEMeasurable.of_eval (fun j =>
      hC.aemeasurable_coarseBlockMatrix_upperLeft_apply_cubeSet Q i j))).aestronglyMeasurable
  have hmS : AEStronglyMeasurable (fun c : RegCoeffField d => coarseSigmaStarInvBlockNorm Q c.toFun) μ := by
    apply continuous_coarse_matNorm.comp_aestronglyMeasurable
    exact (AEMeasurable.of_eval (fun i => AEMeasurable.of_eval (fun j =>
      hC.aemeasurable_coarseBlockMatrix_lowerRight_apply_cubeSet Q i j))).aestronglyMeasurable
  have hi := integrable_skew_square_cube_average hP hκ Q
  have hB := ((integrable_const ν).add (hi.const_mul ν⁻¹)).mul_const (matNorm (1 : Mat d))
  refine hC.integrable_coarseFullBlockMatrixAtCube_of_integrable_diagonalBlockNorms Q
    ((integrable_map_measure hmB ha.aemeasurable).2 ?_)
    ((integrable_map_measure hmS ha.aemeasurable).2 ?_)
  · refine hB.mono' (hmB.comp_measurable ha) (Filter.Eventually.of_forall fun ω => ?_)
    change ‖coarseBBlockNorm Q (a ω).toFun‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (coarseBBlockNorm_nonneg Q _)]
    exact (skew_coarse_norm_bounds ν hν Q (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)).1
  · have hconst : Integrable (fun _ : ShellSequence d => ν⁻¹ * matNorm (1 : Mat d)) P.toMeasure :=
      integrable_const _
    refine hconst.mono' (hmS.comp_measurable ha) (Filter.Eventually.of_forall fun ω => ?_)
    change ‖coarseSigmaStarInvBlockNorm Q (a ω).toFun‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (coarseSigmaStarInvBlockNorm_nonneg Q _)]
    exact (skew_coarse_norm_bounds ν hν Q (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)).2

end SpontaneousStochasticity.Grad
