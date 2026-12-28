module

public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderExcess

/-! # Coordinates of the harmonic slope -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- A Euclidean linear functional gives the slope vector used by the
affine trace and the signed matrix pairing. Its coordinates are the
values on the corresponding basis vectors. -/
theorem localBlock_slopeCoordinates {d : ℕ} (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∃ e : Vec d, (∀ x, vecDot e x = p (toEuc x)) ∧ vecNorm e ≤ Real.sqrt d * ‖p‖ := by
  let e (i : Fin d) := p (toEuc (basisVec i))
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hh := congrArg (p.comp toEuc.toContinuousLinearMap) (sum_smul_basisVec x)
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_eq_mul] at hh
    unfold vecDot
    refine (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hh
  · have hb (i : Fin d) : |e i| ≤ ‖p‖ := by
      rw [← Real.norm_eq_abs]
      refine (p.le_opNorm _).trans_eq ?_
      rw [toEuc_basisVec, PiLp.norm_single, norm_one, mul_one]
    rw [← Real.sqrt_sq (vecNorm_nonneg e), vecNorm_sq_eq_vecNormSq]
    have hsum : vecNormSq e ≤ (d : ℝ) * ‖p‖ ^ 2 := by
      unfold vecNormSq vecDot
      calc
        _ ≤ ∑ _ : Fin d, ‖p‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← pow_two]
          exact sq_le_sq' (abs_le.mp (hb i)).1 (abs_le.mp (hb i)).2
        _ = _ := by simp
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg p)]

end SpontaneousStochasticity.LocalBlock
