module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# Energy and adjoint testing for the killed weak equation

The scalar estimates and adjoint pairing follow by testing any zero-trace
weak solutions, so they apply to the variational Sobolev classes independently
of how representatives are chosen.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)}

private theorem skew_pair {k : Mat d} (hk : matTranspose k = -k) (p q : Vec d) :
    vecDot (matVecMul k p) q = -vecDot (matVecMul k q) p := by
  rw [← vecDot_matVecMul_transpose, hk, neg_matVecMul, vecDot_neg_right, vecDot_comm p]

/-- Transposing the coefficient form reverses the skew part. -/
theorem killedWeak_flux_transpose {k : Mat d} (hk : matTranspose k = -k)
    (nu : ℝ) (p q : Vec d) :
    vecDot (matVecMul (nu • (1 : Mat d) + k) p) q =
      vecDot (matVecMul (nu • (1 : Mat d) - k) q) p := by
  rw [add_matVecMul, sub_matVecMul, sub_eq_add_neg, vecDot_add_left, vecDot_add_left,
    matVecMul_smul_one, matVecMul_smul_one, vecDot_smul_left, vecDot_smul_left,
    vecDot_neg_left,
    skew_pair hk p q, vecDot_comm p q]

/-- The diagonal coefficient form is the viscosity times the gradient energy. -/
theorem killedWeak_gradient_energy {k : CoeffField d} {nu : ℝ}
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (u : H1Function Q) :
    (∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + k x) (u.grad x)) (u.grad x)) =
      nu * ‖u.gradToHilbertVectorL2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change _ = nu * inner ℝ (toHilbertVectorL2OfVecField u.grad_memVectorL2)
    (toHilbertVectorL2OfVecField u.grad_memVectorL2)
  rw [inner_toHilbertVectorL2OfVecField_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  change vecDot (matVecMul (nu • (1 : Mat d) + k x) (u.grad x)) (u.grad x) =
    nu * vecDot (u.grad x) (u.grad x)
  have hskew : vecDot (matVecMul (k x) (u.grad x)) (u.grad x) = 0 := by
    linarith only [skew_pair hx (u.grad x) (u.grad x)]
  rw [add_matVecMul, matVecMul_smul_one, vecDot_add_left, vecDot_smul_left,
    hskew, add_zero]

/-- The integral against a pointwise test function is the scalar Hilbert pairing. -/
theorem killedWeak_scalar_pairing (f : ScalarL2 Q) (v : H1Function Q) :
    (∫ x in Q, f x * v.toFun x) = inner ℝ f v.toScalarL2 := by
  rw [scalarInner_eq_integral]
  apply integral_congr_ae
  filter_upwards [v.coeFn_toScalarL2] with x hx
  exact congrArg (fun t => f x * t) hx.symm

/-- Move the discount term to the left of the weak equation. -/
theorem killedWeak_shifted_test {a : CoeffField d} {lam : ℝ} {f : ScalarL2 Q}
    {u : H1Function Q}
    (hu : IsScalarForcedWeakSolution a Q (fun x => f x - lam * u.toFun x) u)
    (v : H10Function Q) :
    lam * inner ℝ u.toScalarL2 v.toH1Function.toScalarL2 +
        (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (v.toH1Function.grad x)) =
      inner ℝ f v.toH1Function.toScalarL2 := by
  let w := v.toH1Function
  have huv :
      (∫ x in Q, u.toFun x * w.toFun x) = inner ℝ u.toScalarL2 w.toScalarL2 := by
    rw [← killedWeak_scalar_pairing]
    apply integral_congr_ae
    filter_upwards [u.coeFn_toScalarL2] with x hx
    exact congrArg (fun t => t * w.toFun x) hx.symm
  have hg : Integrable (fun x => lam * (u.toFun x * w.toFun x)) (volume.restrict Q) :=
    (u.memL2.integrable_mul w.memL2).const_mul lam
  have hf : Integrable (fun x => f x * w.toFun x) (volume.restrict Q) :=
    (Lp.memLp f).integrable_mul w.memL2
  have h := hu.2 v
  change (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (w.grad x)) =
    ∫ x in Q, (f x - lam * u.toFun x) * w.toFun x at h
  simp only [sub_mul, mul_assoc] at h
  rw [integral_sub hf hg, integral_const_mul, huv, killedWeak_scalar_pairing] at h
  exact eq_of_sub_eq_zero (by linarith only [h])

/-- Two bounds for a scalar-loaded weak solution. -/
theorem killedWeak_l2_bounds {k : CoeffField d} {nu lam : ℝ} (hnu : 0 < nu)
    (hlam : 0 < lam) (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f : ScalarL2 Q) (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function) :
    ‖u.toH1Function.toScalarL2‖ ≤ lam⁻¹ * ‖f‖ ∧
      nu * ‖u.toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤ (4 * lam)⁻¹ * ‖f‖ ^ 2 := by
  have he := killedWeak_shifted_test hu u
  rw [real_inner_self_eq_norm_sq, killedWeak_gradient_energy hk] at he
  let t := ‖u.toH1Function.toScalarL2‖
  let g := nu * ‖u.toH1Function.gradToHilbertVectorL2‖ ^ 2
  have hg : 0 ≤ g := mul_nonneg hnu.le (sq_nonneg _)
  have ht : 0 ≤ t := norm_nonneg _
  have henergy : lam * t ^ 2 + g ≤ ‖f‖ * t :=
    he.le.trans (real_inner_le_norm _ _)
  constructor
  · apply (le_inv_mul_iff₀ hlam).2
    change lam * t ≤ ‖f‖
    rcases ht.eq_or_lt with ht0 | htpos
    · rw [← ht0, mul_zero]
      exact norm_nonneg _
    · apply (mul_le_mul_iff_right₀ htpos).1
      linarith only [henergy, hg, show lam * t ^ 2 = lam * t * t by ring]
  · have h4 : 0 < 4 * lam := by positivity
    apply (le_inv_mul_iff₀ h4).2
    have h := mul_le_mul_of_nonneg_left henergy h4.le
    nlinarith only [h, sq_nonneg (‖f‖ - 2 * lam * t)]

/-- Testing the forward and reversed-stream weak equations against one another
gives the real L² adjoint pairing. -/
theorem killedWeak_adjoint_pairing {k : CoeffField d} {nu lam : ℝ}
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f g : ScalarL2 Q) (u v : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function)
    (hv : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) - k x) Q
      (fun x => g x - lam * v.toH1Function.toFun x) v.toH1Function) :
    inner ℝ f v.toH1Function.toScalarL2 = inner ℝ g u.toH1Function.toScalarL2 := by
  have hflux :
      (∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + k x) (u.toH1Function.grad x))
          (v.toH1Function.grad x)) =
      ∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) - k x) (v.toH1Function.grad x))
        (u.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    exact killedWeak_flux_transpose hx nu _ _
  rw [← killedWeak_shifted_test hu v, ← killedWeak_shifted_test hv u,
    hflux, real_inner_comm]

end SpontaneousStochasticity.Resolvent
