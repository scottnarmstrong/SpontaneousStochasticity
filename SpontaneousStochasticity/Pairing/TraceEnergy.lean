module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.L2Ambient
public import Homogenization.Ambient.CoefficientFieldHilbert
import SpontaneousStochasticity.Resolvent.Energy
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! # Energy estimate with a prescribed lift and a divergence load -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Homogenization MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U : Set (Vec d)}

private theorem pairing_aeStronglyMeasurable_matVecMul {a : CoeffField d} {f : Vec d → Vec d}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    AEStronglyMeasurable (fun x => matVecMul (a x) (f x)) (volume.restrict U) := by
  apply AEMeasurable.aestronglyMeasurable
  apply AEMeasurable.of_eval
  intro i
  have haij (j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volume.restrict U) := by
    have hc : Continuous (fun M : Mat d => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hc.comp_aestronglyMeasurable ha
  have hfj (j : Fin d) : AEStronglyMeasurable (fun x => f x j) (volume.restrict U) :=
    (continuous_apply j).comp_aestronglyMeasurable hf
  have hm := (Finset.aestronglyMeasurable_sum Finset.univ
    (fun j _ => (haij j).mul (hfj j))).aemeasurable
  convert hm using 1
  funext x
  simp only [matVecMul, Finset.sum_apply, Pi.mul_apply]

private theorem pairing_flux_norm_le {A : Mat d} {x : Vec d} {B : ℝ}
    (hB : ‖HilbertVec.applyMat A‖ ≤ B) :
    ‖HilbertVec.ofVec (matVecMul A x)‖ ≤ B * ‖HilbertVec.ofVec x‖ := by
  have h := (HilbertVec.applyMat A).le_opNorm (HilbertVec.ofVec x)
  rw [HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec] at h
  exact h.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

/-- Multiplication by a bounded matrix field preserves the vector L² class. -/
theorem memVectorL2_pairing_flux {a : CoeffField d} {f : Vec d → Vec d} {B : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a x)‖ ≤ B)
    (hf : MemVectorL2 U f) :
    MemVectorL2 U (fun x => matVecMul (a x) (f x)) := by
  have hm := memHilbertVectorL2_hilbertifyVecField hf
  have hmajor := hm.norm.const_mul B
  exact hmajor.mono' (pairing_aeStronglyMeasurable_matVecMul ha hf.aestronglyMeasurable)
    (hB.mono fun x hx => (HilbertVec.norm_le_norm_ofVec _).trans (pairing_flux_norm_le hx))

/-- The Hilbert L² flux norm is bounded by the coefficient operator norm times
the Hilbert L² norm of the input. -/
theorem norm_pairing_flux_le {a : CoeffField d} {f : Vec d → Vec d} {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a x)‖ ≤ B)
    (hf : MemVectorL2 U f) (hflux : MemVectorL2 U (fun x => matVecMul (a x) (f x))) :
    ‖toHilbertVectorL2OfVecField hflux‖ ≤ B * ‖toHilbertVectorL2OfVecField hf‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hB, coeFn_toHilbertVectorL2OfVecField hflux,
    coeFn_toHilbertVectorL2OfVecField hf] with x hx hxe hxf
  rw [hxe, hxf]
  exact pairing_flux_norm_le hx

/-- Subtracting a boundary lift leaves a coercive equation for its zero-trace
remainder. This form keeps the unnormalized Euclidean gradient norms. -/
theorem pairing_gradient_bound_of_lift {ν B : ℝ} (hν : 0 < ν) (hB₀ : 0 ≤ B)
    (hU : IsOpen U) {k : CoeffField d}
    (hk : ∀ᵐ x ∂volume.restrict U, matTranspose (k x) = -k x)
    (ha : AEStronglyMeasurable (fun x => ν • (1 : Mat d) + k x) (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + k x)‖ ≤ B)
    {F : Vec d → Vec d} (hF : MemVectorL2 U F) {u v : H1Function U}
    (hu : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x) U u F)
    (hv : MemH10 U (fun x => u.toFun x - v.toFun x)) :
    ‖u.gradToHilbertVectorL2‖ ≤ ‖v.gradToHilbertVectorL2‖ +
      (‖toHilbertVectorL2OfVecField hF‖ + B * ‖v.gradToHilbertVectorL2‖) / ν := by
  let a := fun x => ν • (1 : Mat d) + k x
  obtain ⟨w, hw⟩ := hv
  let W := w.toH1Function
  have hd : W.grad =ᵐ[volume.restrict U] (u - v).grad :=
    Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU (u := W) (v := u - v)
      (by simpa only [H1Function.sub_toFun, Pi.sub_apply] using EventuallyEq.of_eq hw)
  have heq : ∀ᵐ x ∂volume.restrict U, u.grad x = v.grad x + W.grad x := by
    filter_upwards [hd] with x hx
    rw [hx, H1Function.sub_grad]
    change u.grad x = v.grad x + (u.grad x - v.grad x)
    abel
  have hAu := memVectorL2_pairing_flux ha hB u.grad_memVectorL2
  have hAv := memVectorL2_pairing_flux ha hB v.grad_memVectorL2
  have eq :
      (∫ x in U, vecDot (matVecMul (a x) (W.grad x)) (W.grad x)) =
        -(∫ x in U, vecDot (F x) (W.grad x)) -
          ∫ x in U, vecDot (matVecMul (a x) (v.grad x)) (W.grad x) := by
    calc
      _ = ∫ x in U, vecDot
          (matVecMul (a x) (u.grad x) - matVecMul (a x) (v.grad x)) (W.grad x) := by
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx, matVecMul_add, add_sub_cancel_left]
      _ = _ := by
        rw [integral_vecDot_sub_split hAu hAv (fun _ => rfl) w, hu w]
  rw [Resolvent.killedWeak_gradient_energy hk W] at eq
  have hdual {G : Vec d → Vec d} (hG : MemVectorL2 U G) :
      |∫ x in U, vecDot (G x) (W.grad x)| ≤
        ‖toHilbertVectorL2OfVecField hG‖ * ‖W.gradToHilbertVectorL2‖ := by
    have h := abs_real_inner_le_norm (toHilbertVectorL2OfVecField hG)
      (toHilbertVectorL2OfVecField W.grad_memVectorL2)
    rwa [inner_toHilbertVectorL2OfVecField_eq_integral] at h
  have hW : ‖W.gradToHilbertVectorL2‖ ≤
      (‖toHilbertVectorL2OfVecField hF‖ + B * ‖v.gradToHilbertVectorL2‖) / ν := by
    rcases (norm_nonneg W.gradToHilbertVectorL2).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    rw [le_div_iff₀ hν, mul_comm _ ν]
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← pow_two, eq, add_mul, sub_eq_add_neg]
    apply add_le_add ((neg_le_abs _).trans (hdual hF))
    exact (neg_le_abs _).trans ((hdual hAv).trans
      (mul_le_mul_of_nonneg_right (norm_pairing_flux_le hB v.grad_memVectorL2 hAv) hp.le))
  have hLp : u.gradToHilbertVectorL2 = v.gradToHilbertVectorL2 + W.gradToHilbertVectorL2 := by
    rw [← H1Function.gradToHilbertVectorL2_add]
    apply Lp.ext
    filter_upwards [u.coeFn_gradToHilbertVectorL2,
      (v + W).coeFn_gradToHilbertVectorL2, heq] with x hux hvx hx
    rw [hux, hvx, H1Function.add_grad]
    exact congrArg HilbertVec.ofVec hx
  rw [hLp]
  exact (norm_add_le _ _).trans (add_le_add_right hW _)

end SpontaneousStochasticity.Pairing
