module

public import SpontaneousStochasticity.Deductions.Interior.Kernel
public import SpontaneousStochasticity.Deductions.Interior.WeakEquation
import SpontaneousStochasticity.Deductions.Interior.Smooth
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The discounted equation after interior mollification -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Brown Filter Homogenization MeasureTheory Metric Set Yaglom
open scoped Convolution Topology

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)}

local notation "D" => euclideanCoordDeriv

private theorem integral_kernel (K g : Vec d → ℝ) (x : Vec d) :
    (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = ∫ y, g y * K (x - y) := by
  rw [convolution_def]
  change (∫ y, K y * g (x - y)) = _
  rw [← integral_sub_left_eq_self (fun y => K y * g (x - y)) volume x]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  change K (x - y) * g (x - (x - y)) = _
  rw [sub_sub_cancel, mul_comm]

private theorem integrable_shifted_mul {K g : Vec d → ℝ} (hK : Continuous K)
    (hc : HasCompactSupport K) (hg : Continuous g) (x : Vec d) :
    Integrable (fun y => g y * K (x - y)) volume :=
  (hg.mul (hK.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.subLeft x)).mul_left

/-- Error made by evaluating the drift at the center after mollification.
The two differences use the same center, by cancellation of the constant solution. -/
@[expose] def commutator (K : Vec d → ℝ) (h : SmoothStream d) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ i, ∫ y, ((u y - u x) * (drift h y i - drift h x i)) * D i K (x - y)

private theorem commutator_eq {K : Vec d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (hKc : HasCompactSupport K) (h : SmoothStream d) {u : Vec d → ℝ} (hu : Continuous u)
    (x : Vec d) :
    commutator K h u x = ∑ i, ∫ y, (u y * (drift h y i - drift h x i)) * D i K (x - y) := by
  let ψ := fun y => K (x - y)
  let B (i : Fin d) (y : Vec d) := drift h y i - drift h x i
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hB (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (B i) :=
    ((contDiff_pi.mp (drift_smooth h)) i).sub contDiff_const
  have hDb (y : Vec d) (i : Fin d) : D i (B i) y = D i (fun z => drift h z i) y := by
    unfold B euclideanCoordDeriv
    rw [fderiv_fun_sub (((contDiff_pi.mp (drift_smooth h)) i).differentiable (by simp) y)
      (differentiableAt_const _)]
    simp
  have hBi (i : Fin d) : Integrable (fun y => D i (B i) y * ψ y) volume :=
    ((contDiff_euclideanCoordDeriv (hB i) i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      hψc.mul_left
  have hK' (i : Fin d) (g : Vec d → ℝ) (hg : Continuous g) :
      Integrable (fun y => g y * D i K (x - y)) volume :=
    integrable_shifted_mul (contDiff_euclideanCoordDeriv hK i).continuous
      (hasCompactSupport_euclideanCoordDeriv hKc i) hg x
  have hpart (i : Fin d) :
      (∫ y, B i y * D i K (x - y)) = ∫ y, D i (B i) y * ψ y := by
    have hderiv : Integrable (fun y => B i y * D i ψ y) volume :=
      ((hB i).continuous.mul (contDiff_euclideanCoordDeriv hψ i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv hψc i).mul_left
    have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basisVec i)
      (hBi i) hderiv
      (((hB i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
      (fun y _ => (hB i).differentiable (by simp) y)
      (fun y _ => hψ.differentiable (by simp) y)
    change (∫ y, B i y * D i ψ y) = -(∫ y, D i (B i) y * ψ y) at hi
    simp_rw [ψ, euclideanCoordDeriv_comp_const_sub hK, mul_neg, integral_neg] at hi
    exact neg_injective hi
  have hzero : (∑ i, ∫ y, B i y * D i K (x - y)) = 0 := by
    simp only [hpart]
    rw [← integral_finsetSum _ (fun i _ => hBi i)]
    simp only [← Finset.sum_mul, hDb, drift_divergence, zero_mul, integral_zero]
  have hterm (i : Fin d) :
      (∫ y, ((u y - u x) * B i y) * D i K (x - y)) =
        (∫ y, (u y * B i y) * D i K (x - y)) -
          u x * (∫ y, B i y * D i K (x - y)) := by
    simp_rw [sub_mul, mul_assoc (u x)]
    have hi : Integrable (fun y => u y * B i y * D i K (x - y)) volume :=
      hK' i _ (hu.mul (hB i).continuous)
    have hj : Integrable (fun y => u x * (B i y * D i K (x - y))) volume :=
      (hK' i _ (hB i).continuous).const_mul (u x)
    rw [integral_sub hi hj, integral_const_mul]
  change (∑ i, ∫ y, ((u y - u x) * B i y) * D i K (x - y)) =
    ∑ i, ∫ y, (u y * B i y) * D i K (x - y)
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]

/-- At each point where the kernel is supported inside the cube, the
mollified solution satisfies the discounted equation up to the drift error. -/
theorem mollified_equation (hQ : IsOpen Q) (h : SmoothStream d) {ν a : ℝ}
    {f u : Vec d → ℝ} (hu : PathResults.represents Q ν a h.1 f u) (hf : Continuous f)
    (δ : Ioi (0 : ℝ)) (n : ℕ) (x : Vec d) (hx : closedBall x δ.1 ⊆ Q) :
    discountedSource h ν a (brownianMollify δ n u) x =
      brownianMollify δ n f x + commutator (kernel δ n) h u x := by
  let K := kernel (d := d) δ n
  let ψ := fun y => K (x - y)
  let W := brownianMollify δ n u
  let F := brownianMollify δ n f
  have hK := kernel_smooth (d := d) δ n
  have hKc := kernel_compact (d := d) δ n
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hψs : tsupport ψ ⊆ Q := by
    refine (tsupport_comp_const_sub_subset_closedBall ?_ x).trans hx
    rw [show K = kernel δ n from rfl, kernel_support]
    exact closedBall_subset_closedBall (brownianMollifier_rOut_le (d := d) δ n)
  have hψz (y : Vec d) (hy : y ∉ Q) : ψ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => hy (hψs hz))
  have hW : W x = ∫ y, u y * ψ y := integral_kernel K u x
  have hF : F x = ∫ y, f y * ψ y := integral_kernel K f x
  have hLap : euclideanCoordLaplacian W x = ∫ y, u y * euclideanCoordLaplacian ψ y := by
    change euclideanCoordLaplacian (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = _
    rw [euclideanCoordLaplacian_convolution_left hKc hK hu.1.locallyIntegrable, integral_kernel]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (u y * ·) (euclideanCoordLaplacian_comp_const_sub hK x y).symm)
  have hD (i : Fin d) : D i W x = ∫ y, u y * D i K (x - y) := by
    change D i (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = _
    rw [euclideanCoordDeriv_convolution_left hKc hK hu.1.locallyIntegrable, integral_kernel]
  have hcon (g : Vec d → ℝ) (hg : Continuous g) :
      Integrable (fun y => g y * ψ y) volume :=
    integrable_shifted_mul hK.continuous hKc hg x
  have hw := weak_equation hQ h hu hψ hψc hψs
  have hfull (g : Vec d → ℝ) : (∫ y in Q, u y * g y) = ∫ y, u y * g y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hu.2.1 y hy, zero_mul])
  have hfullLoad : (∫ y in Q, (f y - a * u y) * ψ y) = ∫ y, (f y - a * u y) * ψ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hψz y hy, mul_zero])
  rw [hfull (euclideanCoordLaplacian ψ), hfull (fun y => fderiv ℝ ψ y (drift h y)),
    hfullLoad, ← hLap] at hw
  have hload : (∫ y, (f y - a * u y) * ψ y) = F x - a * W x := by
    simp only [sub_mul, mul_assoc a]
    rw [integral_sub (hcon f hf) ((hcon u hu.1).const_mul a), integral_const_mul, ← hF, ← hW]
  rw [hload] at hw
  let A (i : Fin d) (y : Vec d) := (u y * drift h y i) * D i K (x - y)
  let B (i : Fin d) (y : Vec d) := (u y * drift h x i) * D i K (x - y)
  have hA (i : Fin d) : Integrable (A i) volume :=
    integrable_shifted_mul (contDiff_euclideanCoordDeriv hK i).continuous
      (hasCompactSupport_euclideanCoordDeriv hKc i)
      (hu.1.mul ((continuous_apply i).comp (drift_smooth h).continuous)) x
  have hB (i : Fin d) : Integrable (B i) volume :=
    integrable_shifted_mul (contDiff_euclideanCoordDeriv hK i).continuous
      (hasCompactSupport_euclideanCoordDeriv hKc i) (hu.1.mul continuous_const) x
  have hAdv : (∫ y, u y * fderiv ℝ ψ y (drift h y)) = -(∑ i, ∫ y, A i y) := by
    have hψD (i : Fin d) (y : Vec d) : D i ψ y = -D i K (x - y) :=
      euclideanCoordDeriv_comp_const_sub hK x i y
    have he (y : Vec d) : u y * fderiv ℝ ψ y (drift h y) = -(∑ i, A i y) := by
      simp only [fderiv_eq_vecDot, vecDot, euclideanGradient, hψD,
        mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc, A]
    simp only [he, integral_neg, integral_finsetSum _ (fun i _ => hA i)]
  have hPoint : fderiv ℝ W x (drift h x) = ∑ i, ∫ y, B i y := by
    simp only [fderiv_eq_vecDot, vecDot, euclideanGradient, hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [B]; ring)
  have hErr : commutator K h u x = (∑ i, ∫ y, A i y) - ∑ i, ∫ y, B i y := by
    rw [commutator_eq hK hKc h hu.1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub, sub_mul]
    change (∫ y, A i y - B i y) = _
    exact integral_sub (hA i) (hB i)
  rw [hAdv] at hw
  change a * W x - ν * euclideanCoordLaplacian W x - fderiv ℝ W x (drift h x) =
    F x + commutator K h u x
  rw [hPoint, hErr]
  linarith only [hw]

end

end SpontaneousStochasticity.Deductions.Interior
