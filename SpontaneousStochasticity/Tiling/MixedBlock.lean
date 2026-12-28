module

public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Cauchy--Schwarz for the off-diagonal coarse block -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (Mat Vec BlockVec vecDot vecNormSq matVecMul matTranspose blockVecDot
  blockMatVecMul vecDot_add_right vecDot_comm vecDot_matVecMul_transpose matVecMul_smul
  vecDot_smul_left vecDot_smul_right matVecMul_zero vecDot_zero_left vecDot_zero_right
  neg_matVecMul vecDot_neg_right)
open Homogenization.Book.Ch02
open scoped RealInnerProductSpace

private theorem tiling_block_quadratic {d : ℕ} (U : Domain d) (a : CoeffOn U) (x y : Vec d) :
    blockVecDot (x, y) (blockMatVecMul (coarseBlockMatrix U a) (x, y)) =
      vecDot x (matVecMul (bCoarse U a) x) +
        vecDot y (matVecMul (sigmaStarInvCoarse U a) y) -
        2 * vecDot x (matVecMul (matTranspose (kappaCoarse U a) * sigmaStarInvCoarse U a) y) := by
  let K := kappaCoarse U a
  let S := sigmaStarInvCoarse U a
  have hT : matTranspose (S * K) = matTranspose K * S := by
    change (S * K).transpose = K.transpose * S
    rw [Matrix.transpose_mul, (sigmaStarInvCoarse_isSymm U a).eq]
  rw [(blockCoarseMatrixTheory U a).block_matrix_formula]
  change vecDot x (matVecMul (bCoarse U a) x + matVecMul (-(matTranspose K * S)) y) +
    vecDot y (matVecMul (-(S * K)) x + matVecMul S y) = _
  rw [vecDot_add_right, vecDot_add_right, neg_matVecMul, neg_matVecMul,
    vecDot_neg_right, vecDot_neg_right, ← hT, vecDot_matVecMul_transpose,
    vecDot_comm (matVecMul (S * K) x) y]
  ring

private theorem tiling_cross_sq_le {d : ℕ} (U : Domain d) (a : CoeffOn U) (x y : Vec d) :
    (vecDot x (matVecMul (matTranspose (kappaCoarse U a) * sigmaStarInvCoarse U a) y)) ^ 2 ≤
      vecDot x (matVecMul (bCoarse U a) x) *
        vecDot y (matVecMul (sigmaStarInvCoarse U a) y) := by
  let B := bCoarse U a
  let S := sigmaStarInvCoarse U a
  let K := matTranspose (kappaCoarse U a) * S
  let A := vecDot x (matVecMul B x)
  let C := vecDot y (matVecMul S y)
  let g := vecDot x (matVecMul K y)
  change g ^ 2 ≤ A * C
  have hpos : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul (coarseBlockMatrix U a) X) := by
    intro X
    by_cases hz : X = 0
    · subst X
      simp [blockVecDot, vecDot_zero_left]
    · exact ((blockCoarseMatrixTheory U a).block_matrix_posDef X hz).le
  by_cases hx : x = 0
  · simp [hx, A, g, vecDot_zero_left]
  · have hA : 0 < A := by
      have h := (blockCoarseMatrixTheory U a).block_matrix_posDef (x, 0)
        (fun h => hx (congrArg Prod.fst h))
      rw [tiling_block_quadratic] at h
      simpa only [matVecMul_zero, vecDot_zero_left, vecDot_zero_right, mul_zero,
        add_zero, sub_zero] using h
    have h := hpos (g • x, A • y)
    rw [tiling_block_quadratic] at h
    simp only [matVecMul_smul, vecDot_smul_left, vecDot_smul_right] at h
    change 0 ≤ g * (g * A) + A * (A * C) - 2 * (A * (g * g)) at h
    have he : g * (g * A) + A * (A * C) - 2 * (A * (g * g)) =
        A * (A * C - g ^ 2) := by ring
    rw [he] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hA)

/-- The off-diagonal coarse block has operator norm at most the geometric
mean of the operator norms of the two diagonal blocks. -/
theorem tiling_mixed_block_bound {d : ℕ} (U : Domain d) (a : CoeffOn U) :
    matrixNorm (matTranspose (kappaCoarse U a) * sigmaStarInvCoarse U a) ≤
      Real.sqrt (matrixNorm (bCoarse U a) * matrixNorm (sigmaStarInvCoarse U a)) := by
  let B := bCoarse U a
  let S := sigmaStarInvCoarse U a
  let K := matTranspose (kappaCoarse U a) * S
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (Real.sqrt_nonneg _)
  intro x y hx hy
  let X := WithLp.ofLp x
  let Y := WithLp.ofLp y
  have hn (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ = 1) : vecNormSq (WithLp.ofLp z) = 1 := by
    calc
      vecNormSq (WithLp.ofLp z) = ⟪z, z⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [vecNormSq, vecDot, dotProduct]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hY := hn y hy
  have hX := hn x hx
  have hB := bCoarse_posSemidef U a
  have hS := (sigmaStarInvCoarse_posDef U a).posSemidef
  have hb := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hB Y
  have hs := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hS X
  rw [hY, mul_one, ← matrixNorm_eq_matrixOperatorNorm] at hb
  rw [hX, mul_one, ← matrixNorm_eq_matrixOperatorNorm] at hs
  have hB0 : 0 ≤ matrixNorm B := norm_nonneg _
  have hS0 : 0 ≤ vecDot X (matVecMul S X) := hS.dotProduct_mulVec_nonneg X
  have hsq := (tiling_cross_sq_le U a Y X).trans (mul_le_mul hb hs hS0 hB0)
  rw [RCLike.re_to_real, real_inner_comm, Matrix.inner_toEuclideanCLM]
  change vecDot Y (matVecMul K X) ≤ Real.sqrt (matrixNorm B * matrixNorm S)
  exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq))

/-- The diagonal block norms bound the matched response at reference scalar one. -/
theorem tiling_unit_response_crude {d : ℕ} (U : Domain d) (a : CoeffOn U) (e : Vec d)
    (he : vecNormSq e = 1) :
    responseJ U a e e ≤ matrixNorm (bCoarse U a) + matrixNorm (sigmaStarInvCoarse U a) := by
  let B := bCoarse U a
  let S := sigmaStarInvCoarse U a
  let K := kappaCoarse U a
  have hsym : matTranspose S = S := (sigmaStarInvCoarse_isSymm U a).eq
  have hcross : vecDot e (matVecMul (matTranspose K * S) e) =
      vecDot (matVecMul K e) (matVecMul S e) := by
    rw [← Homogenization.matVecMul_mul, vecDot_matVecMul_transpose]
  have hdiag : vecDot e (matVecMul B e) =
      vecDot e (matVecMul (sigmaCoarse U a) e) +
        vecDot (matVecMul K e) (matVecMul S (matVecMul K e)) := by
    change vecDot e (matVecMul (bCoarse U a) e) = _
    rw [bCoarse, CoarseMatrices.b, coarseMatrices_sigma, coarseMatrices_kappa,
      coarseMatrices_sigmaStarInv, Homogenization.add_matVecMul, vecDot_add_right,
      ← Homogenization.matVecMul_mul, ← Homogenization.matVecMul_mul, vecDot_matVecMul_transpose]
  have hswap : vecDot e (matVecMul S (matVecMul K e)) =
      vecDot (matVecMul K e) (matVecMul S e) := by
    rw [← hsym, vecDot_matVecMul_transpose, hsym, vecDot_comm]
  have hform : responseJ U a e e =
      (1 / 2 : ℝ) * vecDot e (matVecMul B e) +
      (1 / 2 : ℝ) * vecDot e (matVecMul S e) +
      vecDot e (matVecMul (matTranspose K * S) e) - 1 := by
    rw [responseJ_eq_coarseMatrices_formula_canonical, Homogenization.matVecMul_add,
      Homogenization.vecDot_add_left, vecDot_add_right, vecDot_add_right]
    rw [hdiag, hcross, hswap, show vecDot e e = 1 from he]
    ring
  have hb := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef (bCoarse_posSemidef U a) e
  have hs := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef
    (sigmaStarInvCoarse_posDef U a).posSemidef e
  have hm := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (matTranspose K * S) e
  simp only [he, mul_one, ← matrixNorm_eq_matrixOperatorNorm] at hb hs hm
  have hM := tiling_mixed_block_bound U a
  have hmean : Real.sqrt (matrixNorm B * matrixNorm S) ≤ (matrixNorm B + matrixNorm S) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
    · exact div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    · nlinarith only [sq_nonneg (matrixNorm B - matrixNorm S)]
  have hh := (le_abs_self _).trans (hm.trans (hM.trans hmean))
  rw [hform]
  change _ ≤ matrixNorm B + matrixNorm S
  linarith only [hb, hs, hh]

end SpontaneousStochasticity.Tiling
