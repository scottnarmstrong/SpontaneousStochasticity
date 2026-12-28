module

public import Homogenization.Book.Ch02.Block
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Ambient.HilbertFinite
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoarseMatrices
import Mathlib.Tactic.NoncommRing

/-! # A constant skew gauge acts on the doubled coarse matrix by a shear -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

private theorem cellpair_blockMatrix_gauge_congr {d : ℕ} (c : Mat d) (M : CoarseMatrices d) :
    blockMatrixOfCoarseMatrices (gaugeShiftCoarseMatrices (-c) M) =
      blockMatMul (blockMatTranspose (blockG (-c)))
        (blockMatMul (blockMatrixOfCoarseMatrices M) (blockG (-c))) := by
  apply blockMat_ext <;>
    simp [blockMatMul, blockMatTranspose, blockG, blockMatrixOfCoarseMatrices,
      gaugeShiftCoarseMatrices, CoarseMatrices.b, matTranspose, Matrix.transpose_add,
      Matrix.transpose_neg] <;> noncomm_ring

/-- Adding a constant skew matrix to the coefficient conjugates the coarse
quadratic form by the shear `(p,q) ↦ (p,q-cp)`. -/
theorem cellpair_coarseBlockMatrix_add_const_skew {d : ℕ} {U : Domain d}
    {a b : CoeffOn U} {c : Mat d} (hc : matTranspose c = -c)
    (hab : ∀ x, b.toCoeffField x = a.toCoeffField x + c) :
    Book.Ch02.coarseBlockMatrix U b =
      blockMatMul (blockMatTranspose (blockG (-c)))
        (blockMatMul (Book.Ch02.coarseBlockMatrix U a) (blockG (-c))) := by
  have hneg : matTranspose (-c) = -(-c) := by
    simp only [matTranspose, Matrix.transpose_neg]
    exact congrArg Neg.neg hc
  have hsub (x : Vec d) : b.toCoeffField x = a.toCoeffField x - (-c) :=
    (hab x).trans (sub_neg_eq_add _ _).symm
  change blockMatrixOfCoarseMatrices (coarseMatrices U b) = _
  rw [coarseMatrices_sub_const_skew hneg hsub, cellpair_blockMatrix_gauge_congr]
  rfl

/-- The pure-current block, and hence its Euclidean operator norm, is unchanged
by a constant skew gauge. -/
theorem cellpair_sigmaStarInv_add_const_skew {d : ℕ} {U : Domain d}
    {a b : CoeffOn U} {c : Mat d} (hc : matTranspose c = -c)
    (hab : ∀ x, b.toCoeffField x = a.toCoeffField x + c) :
    Book.Ch02.sigmaStarInvCoarse U b = Book.Ch02.sigmaStarInvCoarse U a := by
  have hneg : matTranspose (-c) = -(-c) := by
    simp only [matTranspose, Matrix.transpose_neg]
    exact congrArg Neg.neg hc
  exact sigmaStarInvCoarse_sub_const_skew hneg
    (fun x => (hab x).trans (sub_neg_eq_add _ _).symm)

private theorem cellpair_shear_action {d : ℕ} (c : Mat d) (X : HilbertBlockVec d) :
    HilbertBlockVec.applyBlockMat (blockG (-c)) X =
      X + HilbertBlockVec.ofBlockVec (0, -matVecMul c X.toBlockVec.1) := by
  rw [HilbertBlockVec.applyBlockMat_apply]
  have hG : blockG (-c) = blockGauge (-c) := rfl
  rw [hG, blockMatVecMul_blockGauge, neg_matVecMul]
  have hadd :
      (X.toBlockVec.1, -matVecMul c X.toBlockVec.1 + X.toBlockVec.2) =
        X.toBlockVec + (0, -matVecMul c X.toBlockVec.1) :=
    Prod.ext (add_zero _).symm (add_comm _ _)
  rw [hadd]
  change (HilbertBlockVec.linearEquivBlockVec d).symm
    (X.toBlockVec + (0, -matVecMul c X.toBlockVec.1)) = _
  rw [map_add]
  exact congrArg (fun y => y + HilbertBlockVec.ofBlockVec (0, -matVecMul c X.toBlockVec.1))
    (HilbertBlockVec.ofBlockVec_toBlockVec X)

private theorem cellpair_shear_increment_norm {d : ℕ} (v : Vec d) :
    ‖HilbertBlockVec.ofBlockVec (0, -v)‖ = ‖HilbertVec.ofVec v‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [HilbertBlockVec.norm_sq_eq_components, HilbertBlockVec.potential_ofBlockVec,
    HilbertBlockVec.flux_ofBlockVec]
  change ‖(HilbertVec.linearEquivVec d).symm 0‖ ^ 2 +
    ‖(HilbertVec.linearEquivVec d).symm (-v)‖ ^ 2 =
      ‖(HilbertVec.linearEquivVec d).symm v‖ ^ 2
  simp only [map_zero, map_neg, norm_zero, norm_neg, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add]

/-- The Euclidean operator norm of the shear is at most `1 + |c|`. -/
theorem cellpair_opNorm_blockG_le {d : ℕ} (c : Mat d) :
    ‖HilbertBlockVec.applyBlockMat (blockG (-c))‖ ≤ 1 + matrixOperatorNorm c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [matrixOperatorNorm_nonneg c])
    fun X => ?_
  have hp : ‖X.potential‖ ≤ ‖X‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [HilbertBlockVec.norm_sq_eq_components]
    exact le_add_of_nonneg_right (sq_nonneg ‖X.flux‖)
  rw [cellpair_shear_action]
  calc
    _ ≤ ‖X‖ + ‖HilbertBlockVec.ofBlockVec (0, -matVecMul c X.toBlockVec.1)‖ := norm_add_le _ _
    _ = ‖X‖ + vecNorm (matVecMul c X.toBlockVec.1) := by rw [cellpair_shear_increment_norm]; rfl
    _ ≤ ‖X‖ + matrixOperatorNorm c * ‖X‖ := by
      apply add_le_add_right
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm c X.toBlockVec.1).trans ?_
      change matrixOperatorNorm c * ‖HilbertVec.ofVec X.potential.toVec‖ ≤ _
      rw [HilbertVec.ofVec_toVec]
      exact mul_le_mul_of_nonneg_left hp (matrixOperatorNorm_nonneg c)
    _ = (1 + matrixOperatorNorm c) * ‖X‖ := by ring

end SpontaneousStochasticity.Cellpair
