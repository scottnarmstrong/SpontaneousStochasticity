module

public import Homogenization.Book.Ch02.Block
public import Homogenization.CoarseGraining.BlockFormalism.Structures
public import Mathlib.Analysis.Real.Sqrt
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The unhalved doubled energy controls the swapped pairing -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02

/-- The block reflection implements the inverse, equivalently
`R A⁻¹ R = A` for the swap of potential and current. -/
theorem cellpair_block_reflection_inverse {d : ℕ} {a : Mat d} {lam Lam : ℝ}
    (ha : IsEllipticMatrix lam Lam a) :
    blockMatMul (blockMatrixOfCoeff a) (blockReflect (blockMatrixOfCoeff a)) =
      blockIdentity d :=
  blockMatMul_blockReflect_blockMatrixOfCoeff_eq_id ha

/-- The Cauchy–Schwarz estimate for a gradient-current pair and the swap of
another pair, with the pointwise doubled coefficient as the energy weight. -/
theorem abs_cellpair_swap_le {d : ℕ} {a : Mat d} {lam Lam : ℝ}
    (ha : IsEllipticMatrix lam Lam a) (X Y : BlockVec d) :
    |blockVecDot X Y.swap| ≤
      Real.sqrt (blockVecDot X (blockMatVecMul (blockMatrixOfCoeff a) X)) *
      Real.sqrt (blockVecDot Y (blockMatVecMul (blockMatrixOfCoeff a) Y)) := by
  let A := blockMatrixOfCoeff a
  let eX := blockVecDot X (blockMatVecMul A X)
  let eY := blockVecDot Y (blockMatVecMul A Y)
  let p := blockVecDot X Y.swap
  have hpoly (t : ℝ) : 0 ≤ eX * (t * t) + (-2 * p) * t + eY := by
    have h := block_fenchel ha (t • X) Y.swap
    change 2 * blockVecDot (t • X) Y.swap -
      blockVecDot Y.swap (blockMatVecMul (blockReflect A) Y.swap) ≤
      blockVecDot (t • X) (blockMatVecMul A (t • X)) at h
    rw [blockVecDot_blockMatVecMul_blockReflect, blockMatVecMul_smul,
      blockVecDot_smul_left, blockVecDot_smul_left, blockVecDot_smul_right] at h
    change 2 * (t * p) - eY ≤ t * (t * eX) at h
    nlinarith only [h]
  have hdisc := discrim_le_zero hpoly
  unfold discrim at hdisc
  have hsq : p ^ 2 ≤ eX * eY := by nlinarith only [hdisc]
  change |p| ≤ Real.sqrt eX * Real.sqrt eY
  rw [← Real.sqrt_mul (blockMatrixOfCoeff_quadratic_nonneg ha X)]
  exact Real.abs_le_sqrt hsq

end SpontaneousStochasticity.Cellpair
