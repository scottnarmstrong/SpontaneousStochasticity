module

public import SpontaneousStochasticity.Tiling.MatchedResponse
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Transpose invariance of the single-cube defect and relative ellipticity -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube scalarMatrix matTranspose)
open Homogenization.Book.Ch02
open SpontaneousStochasticity.CoarseObservables (relativeCoarseEllipticity)

/-- Transpose the coefficient field on the entire triadic hierarchy. -/
@[expose] noncomputable def tilingTransposeFamily {d : ℕ} (a : TriadicCoeffFamily d) :
    TriadicCoeffFamily d where
  coeffOn Q := (a.coeffOn Q).transpose
  restrictsTo_of_subset h := CoeffOn.RestrictsTo.transpose (a.restrictsTo_of_subset h)

/-- The diagonal inverse lower block is invariant under transposition. -/
theorem tiling_sigmaInv_transpose {d : ℕ} (U : Domain d) (a : CoeffOn U) :
    sigmaStarInvCoarse U a.transpose = sigmaStarInvCoarse U a := by
  have h := (blockCoarseMatrixTheory U a).adjoint_sigmaStar
  have hi (b : CoeffOn U) :
      sigmaStarCoarse U b * sigmaStarInvCoarse U b = 1 :=
    sigmaStarCoarse_mul_sigmaStarInvCoarse ((Matrix.isUnit_iff_isUnit_det (sigmaStarInvCoarse U b)).mp
      (sigmaStarInvCoarse_posDef U b).isUnit)
  have hj : sigmaStarInvCoarse U a * sigmaStarCoarse U a = 1 :=
    sigmaStarInvCoarse_mul_sigmaStarCoarse ((Matrix.isUnit_iff_isUnit_det (sigmaStarInvCoarse U a)).mp
      (sigmaStarInvCoarse_posDef U a).isUnit)
  calc
    _ = sigmaStarInvCoarse U a * (sigmaStarCoarse U a.transpose *
          sigmaStarInvCoarse U a.transpose) := by rw [← mul_assoc, h, hj, one_mul]
    _ = _ := by rw [hi, mul_one]

/-- The diagonal upper block is invariant under transposition. -/
theorem tiling_b_transpose {d : ℕ} (U : Domain d) (a : CoeffOn U) :
    bCoarse U a.transpose = bCoarse U a := by
  have hK := (blockCoarseMatrixTheory U a).adjoint_kappa
  have hσ := (blockCoarseMatrixTheory U a).adjoint_sigma
  simp only [bCoarse, CoarseMatrices.b, coarseMatrices_sigma, coarseMatrices_kappa,
    coarseMatrices_sigmaStarInv, hσ, hK, tiling_sigmaInv_transpose, matTranspose,
    Matrix.transpose_neg, neg_mul, mul_neg, neg_neg]

/-- Transposing the coefficient leaves both terms in the relative ellipticity fixed. -/
theorem tiling_Z_transpose {d : ℕ} (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (s : ℝ) (s₀ : {r : ℝ // 0 < r}) :
    relativeCoarseEllipticity Q (tilingTransposeFamily a) s s₀ =
      relativeCoarseEllipticity Q a s s₀ := by
  simp only [relativeCoarseEllipticity, LambdaSq_finite, lambdaSq_finite,
    LambdaSqFinite, lambdaSqFinite, maxDescendantBMatrixNormAtScale,
    maxDescendantSigmaStarInvMatrixNormAtScale, coarseBMatrixNorm,
    coarseSigmaStarInvMatrixNorm, tilingTransposeFamily, tiling_b_transpose,
    tiling_sigmaInv_transpose]

/-- Transposition exchanges the two scalar orientations in the maximum. -/
theorem tiling_cubeDefect_transpose {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    normalizedBlockResponseMax Q (tilingTransposeFamily a) (scalarMatrix s₀) =
      normalizedBlockResponseMax Q a (scalarMatrix s₀) := by
  rw [tiling_cubeDefect_eq_scalar_sup, tiling_cubeDefect_eq_scalar_sup]
  simp only [tilingTransposeFamily, responseJ_eq_ofAEEq (a.coeffOn Q).transpose_transpose_aeeq,
    or_comm]

end SpontaneousStochasticity.Tiling
