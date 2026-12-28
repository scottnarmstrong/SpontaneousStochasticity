module

public import SpontaneousStochasticity.Sharp.Heat.Density
import SpontaneousStochasticity.Sharp.Heat.Decay
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Smoothness and decay of the unit-time heat kernel -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set

noncomputable section

variable {d : ℕ}

private def form (d : ℕ) : Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
  (-1/4 : ℝ) • ∑ i : Fin d, (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)

private theorem form_apply (x y : Vec d) : form d x y = (-1/4 : ℝ) * vecDot x y := by
  simp [form, vecDot]

private theorem form_diag (x : Vec d) : form d x x = -(euclideanNorm x)^2/4 := by
  rw [form_apply, euclideanNorm_sq, vecNormSq]
  ring

private def coeff (d : ℕ) := (Real.sqrt (2 * Real.pi * 2))⁻¹ ^ d

/-- The unit-time kernel in displacement coordinates. -/
@[expose] def unitKernel (x : Vec d) : ℝ := productDensity 2 0 x

private theorem unitKernel_eq :
    (unitKernel : Vec d → ℝ) = fun x => coeff d * Real.exp (form d x x) := by
  funext x
  simp only [unitKernel, productDensity, gaussianPDFReal, Pi.zero_apply, sub_zero,
    NNReal.coe_ofNat, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, coeff]
  rw [form_diag, euclideanNorm_sq, vecNormSq, vecDot, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp [sq, show (2:ℝ)*2 = 4 by norm_num]

/-- At time one, the translated density is an even function of the displacement. -/
theorem density_one_eq (x y : Vec d) : productDensity 2 x y = unitKernel (x-y) := by
  simp only [unitKernel, productDensity, gaussianPDFReal, Pi.zero_apply, sub_zero, Pi.sub_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_sq_comm]

/-- The unit-time kernel is smooth. -/
theorem smooth_kernel : ContDiff ℝ (⊤ : ℕ∞) (unitKernel : Vec d → ℝ) := by
  rw [unitKernel_eq]
  exact contDiff_const.mul (((form d).contDiff.clm_apply contDiff_id).exp)

private theorem score :
    fderiv ℝ (unitKernel : Vec d → ℝ) =
      fun x => unitKernel x • (form d + (form d).flip) x := by
  funext x
  rw [unitKernel_eq]
  have h := (((form d).hasFDerivAt.clm_apply (hasFDerivAt_id x)).exp.const_mul (coeff d))
  rw [ContinuousLinearMap.comp_id] at h
  simpa only [id_eq, smul_smul, add_apply] using h.fderiv

private theorem base_decay (k : ℕ) :
    ∃ C : ℝ, ∀ x : Vec d, (1+‖x‖)^k * ‖unitKernel x‖ ≤ C := by
  refine ⟨|coeff d| * Real.exp ((k:ℝ)^2), fun x => ?_⟩
  simp only [unitKernel_eq, form_diag, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : 1+‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (euclideanNorm x - 2*k),
    mul_le_mul_of_nonneg_left (norm_le_euclideanNorm x) (Nat.cast_nonneg (α := ℝ) k)]

/-- Every derivative of the Gaussian decays faster than any power of the distance. -/
theorem kernel_decay (n k : ℕ) :
    ∃ C : ℝ, ∀ x : Vec d, (1+‖x‖)^k * ‖iteratedFDeriv ℝ n unitKernel x‖ ≤ C :=
  rapid_decay_of_linear_score _ _ smooth_kernel score base_decay n k

end
end SpontaneousStochasticity.Sharp.Heat
