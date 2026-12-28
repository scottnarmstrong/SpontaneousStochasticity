module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Ambient.CoefficientFieldHilbert
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import SpontaneousStochasticity.Resolvent.Energy

/-! # Energy estimate with simultaneous changes in trace and coefficient -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open scoped RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)}

private theorem flux_pairing_bound {F : Vec d → Vec d} (hF : MemVectorL2 Q F)
    (u v : H1Function Q) {B : ℝ}
    (hbound : ∀ᵐ x ∂volume.restrict Q,
      ‖HilbertVec.ofVec (F x)‖ ≤ B * ‖HilbertVec.ofVec (u.grad x)‖) :
    |∫ x in Q, vecDot (F x) (v.grad x)| ≤
      B * ‖u.gradToHilbertVectorL2‖ * ‖v.gradToHilbertVectorL2‖ := by
  let G := toHilbertVectorL2OfVecField hF
  have he : G =ᵐ[volume.restrict Q] fun x => HilbertVec.ofVec (F x) := by
    exact (memHilbertVectorL2_hilbertifyVecField hF).coeFn_toLp
  have hnorm : ‖G‖ ≤ B * ‖u.gradToHilbertVectorL2‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he, u.coeFn_gradToHilbertVectorL2, hbound] with x hx hux hbx
    rwa [hx, hux]
  have hp := abs_real_inner_le_norm G v.gradToHilbertVectorL2
  rw [show v.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField v.grad_memVectorL2 from rfl,
    inner_toHilbertVectorL2OfVecField_eq_integral] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private theorem flux_sub {a b : CoeffField d} {lam Lam lam' Lam' : ℝ}
    (ha : IsEllipticFieldOn lam Lam Q a) (hb : IsEllipticFieldOn lam' Lam' Q b)
    (u : H1Function Q) :
    MemVectorL2 Q (fun x => matVecMul (a x - b x) (u.grad x)) := by
  have h₁ := memVectorL2_matVecMul_of_isEllipticFieldOn ha u.grad_memVectorL2
  have h₂ := memVectorL2_matVecMul_of_isEllipticFieldOn hb u.grad_memVectorL2
  simp only [sub_matVecMul]
  exact h₁.sub h₂

private theorem tested_difference {a b : CoeffField d} {lam Lam lam' Lam' : ℝ}
    (ha : IsEllipticFieldOn lam Lam Q a) (hb : IsEllipticFieldOn lam' Lam' Q b)
    {u v f : H1Function Q} {w : H10Function Q}
    (hw : ∀ x, v.grad x = f.grad x + w.toH1Function.grad x) {g : Vec d → Vec d}
    (hv : IsDivFormWeakSolutionOn a Q v g) (hu : IsDivFormWeakSolutionOn b Q u g) :
    (∫ x in Q, vecDot (matVecMul (a x) (w.toH1Function.grad x)) (w.toH1Function.grad x)) =
      -(∫ x in Q, vecDot (matVecMul (a x) ((f - u).grad x)) (w.toH1Function.grad x)) -
        ∫ x in Q, vecDot (matVecMul (a x - b x) (u.grad x)) (w.toH1Function.grad x) := by
  have hA (t : H1Function Q) := memVectorL2_matVecMul_of_isEllipticFieldOn ha t.grad_memVectorL2
  have hB := memVectorL2_matVecMul_of_isEllipticFieldOn hb u.grad_memVectorL2
  have hsplit₁ : ∀ x, matVecMul (a x) (w.toH1Function.grad x) =
      matVecMul (a x) (v.grad x) - matVecMul (a x) (f.grad x) := by
    intro x
    rw [hw x, matVecMul_add, add_sub_cancel_left]
  have hsplit₂ : ∀ x, matVecMul (a x) ((f - u).grad x) =
      matVecMul (a x) (f.grad x) - matVecMul (a x) (u.grad x) := by
    intro x
    rw [H1Function.sub_grad]
    change matVecMul (a x) (f.grad x - u.grad x) = _
    rw [sub_eq_add_neg, matVecMul_add, matVecMul_neg, ← sub_eq_add_neg]
  have hsplit₃ : ∀ x, matVecMul (a x - b x) (u.grad x) =
      matVecMul (a x) (u.grad x) - matVecMul (b x) (u.grad x) :=
    fun x => sub_matVecMul (a x) (b x) (u.grad x)
  rw [integral_vecDot_sub_split (hA v) (hA f) hsplit₁ w,
    integral_vecDot_sub_split (hA f) (hA u) hsplit₂ w,
    integral_vecDot_sub_split (hA u) hB hsplit₃ w, hv w, hu w]
  ring

/-- An approximation energy estimate in Euclidean gradient norms. Here B is
an essential operator-norm bound for the viscous coefficient and ε bounds
the difference of the two coefficients after recentering. -/
theorem holdercut_approximation_energy {nu B ε Lam lam' Lam' : ℝ} (_hnu : 0 < nu)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) {k b : CoeffField d}
    (hskew : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (ha : IsEllipticFieldOn nu Lam Q (fun x => nu • (1 : Mat d) + k x))
    (hb : IsEllipticFieldOn lam' Lam' Q b)
    (haB : ∀ᵐ x ∂volume.restrict Q, ‖HilbertVec.applyMat (nu • (1 : Mat d) + k x)‖ ≤ B)
    (hab : ∀ᵐ x ∂volume.restrict Q,
      ‖HilbertVec.applyMat (nu • (1 : Mat d) + k x - b x)‖ ≤ ε)
    {g : Vec d → Vec d} {u v f : H1Function Q} {w : H10Function Q}
    (hv : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + k x) Q v g)
    (hu : IsDivFormWeakSolutionOn b Q u g)
    (hw : ∀ x, v.grad x = f.grad x + w.toH1Function.grad x) :
    nu * ‖w.toH1Function.gradToHilbertVectorL2‖ ≤
      B * ‖(f - u).gradToHilbertVectorL2‖ + ε * ‖u.gradToHilbertVectorL2‖ := by
  let a := fun x => nu • (1 : Mat d) + k x
  let W := w.toH1Function
  have he := tested_difference ha hb hw hv hu
  rw [Resolvent.killedWeak_gradient_energy hskew W] at he
  have h₁ := flux_pairing_bound
    (memVectorL2_matVecMul_of_isEllipticFieldOn ha (f - u).grad_memVectorL2)
    (f - u) W (by
      filter_upwards [haB] with x hx
      rw [← HilbertVec.toVec_ofVec ((f - u).grad x), ← HilbertVec.applyMat_apply]
      exact ((HilbertVec.applyMat (a x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have h₂ := flux_pairing_bound (flux_sub ha hb u) u W (by
    filter_upwards [hab] with x hx
    rw [← HilbertVec.toVec_ofVec (u.grad x), ← HilbertVec.applyMat_apply]
    exact ((HilbertVec.applyMat (a x - b x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  change nu * ‖W.gradToHilbertVectorL2‖ ≤ _
  rcases (norm_nonneg W.gradToHilbertVectorL2).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc nu, ← pow_two, he, add_mul, sub_eq_add_neg]
    exact add_le_add ((neg_le_abs _).trans h₁) ((neg_le_abs _).trans h₂)

end SpontaneousStochasticity.Holdercut
