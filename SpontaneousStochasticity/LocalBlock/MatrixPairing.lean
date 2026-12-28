module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Ambient.BlockMatrix

/-! # The signed matrix term in the child pairing -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02

/-- The basis-potential products give the signed bilinear matrix
pairing. This identity precedes taking any absolute values. -/
theorem localBlock_matrixPairing_eq {d : ℕ} (U : Set (Vec d))
    (p q : Vec d) (u v : Fin d → Vec d → Vec d) (ψ : Vec d → ℝ)
    (s : ℝ)
    (hi : ∀ i j, IntegrableOn (fun x => ψ x * vecDot (u i x) (v j x)) U) :
    let M : Mat d := fun i j => s * volumeAverage U (fun x => ψ x * vecDot (u i x) (v j x))
    s * volumeAverage U
        (fun x => ψ x * vecDot (∑ i, p i • u i x) (∑ j, q j • v j x)) =
      vecDot p (matVecMul M q) := by
  intro M
  classical
  have he (x : Vec d) :
      ψ x * vecDot (∑ i, p i • u i x) (∑ j, q j • v j x) =
        ∑ i, ∑ j, (p i * q j) * (ψ x * vecDot (u i x) (v j x)) := by
    have hl (S : Finset (Fin d)) (w : Vec d) : vecDot (∑ i ∈ S, p i • u i x) w =
        ∑ i ∈ S, p i * vecDot (u i x) w := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, vecDot_zero_left]
      | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left,
          vecDot_smul_left, ih]
    have hr (S : Finset (Fin d)) (w : Vec d) : vecDot w (∑ j ∈ S, q j • v j x) =
        ∑ j ∈ S, q j * vecDot w (v j x) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, vecDot_zero_right]
      | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_right,
          vecDot_smul_right, ih]
    rw [hl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  unfold volumeAverage
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ => (hi _ j).const_mul _), integral_const_mul]
  let I (i j : Fin d) := ∫ x in U, ψ x * vecDot (u i x) (v j x)
  let t := (volume U).toReal⁻¹
  change s * (t * ∑ i, ∑ j, (p i * q j) * I i j) =
    ∑ i, p i * ∑ j, (s * (t * I i j)) * q j
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The absolute value of the signed main term uses the operator norm
times the lengths of the two slopes. -/
theorem localBlock_abs_matrixPairing_le {d : ℕ} (A : Mat d) (p q : Vec d) :
    |vecDot p (matVecMul A q)| ≤ vecNorm p * vecNorm q * matrixOperatorNorm A := by
  calc
    _ ≤ vecNorm p * vecNorm (matVecMul A q) := abs_vecDot_le_vecNorm_mul_vecNorm _ _
    _ ≤ vecNorm p * (matrixOperatorNorm A * vecNorm q) :=
      mul_le_mul_of_nonneg_left (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _) (vecNorm_nonneg _)
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
