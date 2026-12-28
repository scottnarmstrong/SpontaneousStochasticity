module

public import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
public import Homogenization.Book.Ch02.Theorems.DoubledMu
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.SubadditivityScaling
import Homogenization.CoarseGraining.BlockFormalism.MatrixIdentities
import Homogenization.Geometry.SignedPermutation

/-! # The doubled variational observables

The block matrix and response use the Chapter 2 coefficient interface.
The pointwise quadratic form below specializes the block matrix to a
constant positive symmetric part and a skew perturbation.
-/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization Homogenization.Book.Ch02

variable {d : ℕ}

theorem cutoff_block_quadratic (nu : ℝ) (hnu : 0 < nu)
    (kappa : Mat d) (hkappa : matTranspose kappa = -kappa) (p q : Vec d) :
    blockVecDot (p, q)
        (blockMatVecMul (blockMatrixOfCoeff (nu • (1 : Mat d) + kappa)) (p, q)) =
      nu * vecNormSq p + nu⁻¹ * vecNormSq (q - matVecMul kappa p) := by
  let a := nu • (1 : Mat d) + kappa
  have htrans : matTranspose a = nu • (1 : Mat d) - kappa := by
    change Matrix.transpose (nu • (1 : Mat d) + kappa) = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rw [show Matrix.transpose kappa = -kappa from hkappa, sub_eq_add_neg]
  have hs : symmPart a = nu • (1 : Mat d) := by
    rw [symmPart_eq_smul_add_transpose, htrans]
    ext i j
    simp only [a, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hk : skewPart a = kappa := by
    rw [skewPart_eq_smul_sub_transpose, htrans]
    ext i j
    simp only [a, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hm (r : ℝ) (x : Vec d) : matVecMul (r • (1 : Mat d)) x = r • x := by
    change (r • (1 : Mat d)).mulVec x = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  change blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff a) (p, q)) = _
  rw [blockMatrixOfCoeff_quadratic_eq, hs, hk,
    nonsing_inv_smul nu hnu.ne' (by simp), inv_one, hm, hm,
    vecDot_smul_right, vecDot_smul_right]
  rfl

/-- On the Chapter 2 domain carrier, the doubled form is the attained
minimum of the average energy over potential and solenoidal perturbations. -/
theorem cutoff_coarse_quadratic_isLeast (U : Domain d) (a : CoeffOn U) (P : BlockVec d) :
    IsLeast (doubledMuValueSet U a P)
      ((1 / 2 : ℝ) * blockVecDot P
        (blockMatVecMul (Homogenization.Book.Ch02.coarseBlockMatrix U a) P)) := by
  obtain ⟨X, hX⟩ := (doubledMuTheory U a).minimizer_exists P
  have hmin : IsLeast (doubledMuValueSet U a P) (doubledMuValue U a X) := by
    refine ⟨⟨X, hX.1, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    exact hX.2 Y hY
  rw [← hmin.csInf_eq, ← doubledMu, (doubledMuTheory U a).mu_quadratic P] at hmin
  exact hmin

/-- The swapped inverse has the two coarse quadratic forms in the doubled
response identity of Section 3. -/
theorem cutoff_doubled_response_eq (U : Domain d) (a : CoeffOn U)
    (P P' : BlockVec d) :
    doubledResponseJ U a P P' =
      (1 / 2 : ℝ) * blockVecDot P
        (blockMatVecMul (Homogenization.Book.Ch02.coarseBlockMatrix U a) P) +
      (1 / 2 : ℝ) * blockVecDot P'
        (blockMatVecMul (blockReflect (Homogenization.Book.Ch02.coarseBlockMatrix U a)) P') -
      blockVecDot P P' := by
  rw [(blockCoarseMatrixTheory U a).doubled_response_splitting,
    (blockCoarseMatrixTheory U a).starred_inverse_formula]

/-- Subadditivity on a finite triadic partition with its normalized weights. -/
theorem cutoff_doubled_response_subadditive (U : Domain d) (a : CoeffOn U)
    (D : DomainPartition U) (aCell : ∀ i : D.Cell, CoeffOn (D.cell i))
    (hCell : ∀ i : D.Cell, CoeffOn.RestrictsTo a (aCell i)) (P P' : BlockVec d) :
    doubledResponseJ U a P P' ≤
      D.weightedAverage (fun i => doubledResponseJ (D.cell i) (aCell i) P P') := by
  rcases P with ⟨p, q⟩
  rcases P' with ⟨q', p'⟩
  simp only [(doubledResponseTheory _ _).doubled_response_by_scalar]
  have h1 := (responseSubadditivityAndScalingTheory U a).responseJ_subadditive
    D aCell hCell (p - p') (q' - q)
  have h2 := (responseSubadditivityAndScalingTheory U a.transpose).responseJ_subadditive
    D (fun i => (aCell i).transpose) (fun i => (hCell i).transpose) (p' + p) (q' + q)
  calc
    _ ≤ (1 / 2 : ℝ) *
          D.weightedAverage (fun i => responseJ (D.cell i) (aCell i) (p - p') (q' - q)) +
        (1 / 2 : ℝ) *
          D.weightedAverage (fun i => responseJ (D.cell i) (aCell i).transpose (p' + p) (q' + q)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by
      unfold DomainPartition.weightedAverage
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end SpontaneousStochasticity.CoarseObservables
