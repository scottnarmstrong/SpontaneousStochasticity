module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Homogenization.Besov.Basic
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Basic

/-! # Subadditivity of both coarse ellipticity blocks -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization
open Homogenization.Book.Ch02
  (TriadicCoeffFamily cubeDomain descendantsDomainPartition descendantsDomainPartition_weightedBlockAverage
    coarseBMatrixNorm coarseSigmaStarInvMatrixNorm matrixNorm_eq_matrixOperatorNorm
    matrixNorm_le_of_matLoewnerLE_of_posSemidef matrixOperatorNorm_descendantsAverageMat_le_descendantsAverage)

private theorem finiteCutoff_block_norm_average {d : ℕ} (Q : TriadicCube d) (j : ℕ)
    (A : Mat d) (F : TriadicCube d → Mat d)
    (hA : A.PosSemidef) (hF : ∀ R ∈ descendantsAtDepth Q j, (F R).PosSemidef)
    (h : MatLoewnerLE A (descendantsAverageMat Q j F)) :
    Book.Ch02.matrixNorm A ≤ descendantsAverage Q j (fun R => Book.Ch02.matrixNorm (F R)) := by
  have hnorm := matrixNorm_le_of_matLoewnerLE_of_posSemidef hA
    (descendantsAverageMat_posSemidef hF) h
  exact hnorm.trans (by
    simp_rw [matrixNorm_eq_matrixOperatorNorm]
    exact matrixOperatorNorm_descendantsAverageMat_le_descendantsAverage Q j F)

/-- The operator norm of either diagonal coarse block is at most the
average of its child norms on the descendant tiling. -/
theorem finiteCutoff_coarse_blocks_le_tile_average {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (j : ℕ) :
    coarseBMatrixNorm Q F ≤ descendantsAverage Q j (fun R => coarseBMatrixNorm R F) ∧
      coarseSigmaStarInvMatrixNorm Q F ≤
        descendantsAverage Q j (fun R => coarseSigmaStarInvMatrixNorm R F) := by
  let A (R : TriadicCube d) := Book.Ch02.coarseBlockMatrix (cubeDomain R) (F.coeffOn R)
  let W := descendantsDomainPartition Q j
  have hc : ∀ R : W.Cell, Book.Ch02.CoeffOn.RestrictsTo (F.coeffOn Q) (F.coeffOn R.1) := by
    intro R
    apply F.restrictsTo_descendant (k := Q.scale - (j : ℤ)) (by omega)
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega), show
      (Q.scale - (Q.scale - (j : ℤ))).toNat = j by omega]
    exact R.2
  have h := (Book.Ch02.blockCoarseMatrixTheory (cubeDomain Q) (F.coeffOn Q)).block_matrix_subadditive
    W (fun R : W.Cell => F.coeffOn R.1) hc
  change BlockMatLoewnerLE (A Q) (W.weightedBlockAverage (fun R : W.Cell => A R.1)) at h
  have he : W.weightedBlockAverage (fun R : W.Cell => A R.1) = descendantsAverageBlockMat Q j A :=
    descendantsDomainPartition_weightedBlockAverage Q j A
  rw [he] at h
  have hB (R : TriadicCube d) : (A R).upperLeft.PosSemidef := by
    dsimp only [A]
    rw [Book.Ch02.coarseBlockMatrix_upperLeft]
    exact (Book.Ch02.bCoarse_posDef _ _).posSemidef
  have hS (R : TriadicCube d) : (A R).lowerRight.PosSemidef := by
    dsimp only [A]
    rw [Book.Ch02.coarseBlockMatrix_lowerRight]
    exact (Book.Ch02.sigmaStarInvCoarse_posDef _ _).posSemidef
  have hB' : MatLoewnerLE (A Q).upperLeft
      (descendantsAverageMat Q j (fun R => (A R).upperLeft)) := by
    intro x
    have hh := h (x, 0)
    simpa [blockVecDot, blockMatVecMul, descendantsAverageBlockMat, matVecMul_zero, vecDot_zero_left]
      using hh
  have hS' : MatLoewnerLE (A Q).lowerRight
      (descendantsAverageMat Q j (fun R => (A R).lowerRight)) := by
    intro x
    have hh := h (0, x)
    simpa [blockVecDot, blockMatVecMul, descendantsAverageBlockMat, matVecMul_zero, vecDot_zero_left]
      using hh
  have hb := finiteCutoff_block_norm_average Q j _ _ (hB Q) (fun R _ => hB R) hB'
  have hs := finiteCutoff_block_norm_average Q j _ _ (hS Q) (fun R _ => hS R) hS'
  simpa only [A, Book.Ch02.coarseBlockMatrix_upperLeft, Book.Ch02.coarseBlockMatrix_lowerRight,
    coarseBMatrixNorm, coarseSigmaStarInvMatrixNorm] using And.intro hb hs

end SpontaneousStochasticity.Defect
