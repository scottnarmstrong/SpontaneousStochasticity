module

public import Homogenization.Book.Ch02.DoubledResponse
public import Homogenization.CoarseGraining.BlockFormalism.Structures
import Homogenization.Book.Ch02.Theorems.DoubledMu
import Homogenization.CoarseGraining.BlockFormalism.MatrixIdentities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The unhalved energy and its cell minimum in §10 -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory
open Homogenization.Book.Ch02

/-- The doubled coefficient's quadratic form is the sum of the symmetric
gradient energy and the inverse-symmetric energy of the current residual. -/
theorem cellpair_block_quadratic_eq {d : ℕ} (a : Mat d) (p q : Vec d) :
    blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff a) (p, q)) =
      vecDot p (matVecMul (symmPart a) p) +
        vecDot (q - matVecMul (skewPart a) p)
          (matVecMul (symmPart a)⁻¹ (q - matVecMul (skewPart a) p)) :=
  blockMatrixOfCoeff_quadratic_eq a p q

private theorem doubledMuValue_twice_eq_average_quadratic {d : ℕ}
    (U : Domain d) (a : CoeffOn U) (X : DoubledField d) :
    2 * doubledMuValue U a X =
      Book.Ch02.average U (fun x => blockVecDot (X.eval x)
        (blockMatVecMul (blockMatrixField a x) (X.eval x))) := by
  unfold doubledMuValue Book.Ch02.average blockEnergyDensityAt
  rw [integral_const_mul]
  ring

/-- The doubled coarse form is the attained minimum of the unhalved average
energy on the affine zero-trace potential and zero-normal current class. -/
theorem exists_cellpair_minimum_quadratic {d : ℕ}
    (U : Domain d) (a : CoeffOn U) (P : BlockVec d) :
    ∃ X : DoubledField d, IsDoubledMuAdmissible U P X ∧
      blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) =
        Book.Ch02.average U (fun x => blockVecDot (X.eval x)
          (blockMatVecMul (blockMatrixField a x) (X.eval x))) ∧
      ∀ Y : DoubledField d, IsDoubledMuAdmissible U P Y →
        blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) ≤
          Book.Ch02.average U (fun x => blockVecDot (Y.eval x)
            (blockMatVecMul (blockMatrixField a x) (Y.eval x))) := by
  have h := doubledMuTheory U a
  obtain ⟨X, hX⟩ := h.minimizer_exists P
  have hvalue : blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) =
      2 * doubledMuValue U a X := by
    rw [hX.doubledMuValue_eq_doubledMu, h.mu_quadratic]
    ring
  refine ⟨X, hX.1, hvalue.trans (doubledMuValue_twice_eq_average_quadratic U a X),
    fun Y hY => ?_⟩
  rw [hvalue, ← doubledMuValue_twice_eq_average_quadratic]
  exact mul_le_mul_of_nonneg_left (hX.2 Y hY) (by norm_num)

end SpontaneousStochasticity.Cellpair
