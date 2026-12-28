module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Brown.Mollification
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The weak equation with the smooth column drift -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown DivergenceFormProcess.Form Homogenization MeasureTheory Set Yaglom
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)}

local notation "D" => euclideanCoordDeriv

theorem fderiv_eq_vecDot (g : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ g x v = vecDot v (euclideanGradient g x) := by
  have hb : (∑ i, v i • basisVec i) = v := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [← hb]
  simp [map_sum, map_smul, smul_eq_mul, vecDot, euclideanGradient, euclideanCoordDeriv]

theorem drift_divergence (h : SmoothStream d) (x : Vec d) :
    ∑ i, D i (fun y => drift h y i) x = 0 :=
  (streamVelocity_smooth_compact_divergence_free h).2.2 x

theorem coord_mul {f g : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin d) (x : Vec d) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  unfold euclideanCoordDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem skew_hessian_cancel (h : SmoothStream d) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Vec d) :
    ∑ j, ∑ i, h.1 x i j * D j (D i ψ) x = 0 := by
  let H (j i : Fin d) := h.1 x i j * D j (D i ψ) x
  have hs (j i : Fin d) : H j i = -H i j := by
    have hij := congrArg (fun A : Mat d => A j i) (h.2.2.2 x)
    change h.1 x i j = -h.1 x j i at hij
    change h.1 x i j * D j (D i ψ) x = -(h.1 x j i * D i (D j ψ) x)
    rw [show D j (D i ψ) x = D i (D j ψ) x from
      smoothScalar_mixed_deriv hψ x (basisVec i) (basisVec j), hij, neg_mul]
  change ∑ j, ∑ i, H j i = 0
  have he : (∑ j, ∑ i, H j i) = -(∑ j, ∑ i, H j i) := by
    calc
      _ = ∑ i, ∑ j, H j i := Finset.sum_comm
      _ = ∑ i, ∑ j, -H i j := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hs j i
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [he]

private theorem skew_pairing (h : SmoothStream d) (u : H1Function Q)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Q) :
    (∫ y in Q, vecDot (matVecMul (h.1 y) (u.grad y)) (euclideanGradient ψ y)) =
      ∫ y in Q, u y * fderiv ℝ ψ y (drift h y) := by
  let P (j i : Fin d) (y : Vec d) := h.1 y i j * D i ψ y
  have hentry (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun y => h.1 y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp h.2.1 i)) j
  have hP (j i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (P j i) :=
    (hentry i j).mul (contDiff_euclideanCoordDeriv hψ i)
  have hPc (j i : Fin d) : HasCompactSupport (P j i) :=
    (hasCompactSupport_euclideanCoordDeriv hc i).mul_left
  have hPs (j i : Fin d) : tsupport (P j i) ⊆ Q :=
    (closure_mono (Function.support_mul_subset_right _ _)).trans
      ((tsupport_euclideanCoordDeriv_subset_tsupport i ψ).trans hs)
  have hI (j i : Fin d) : Integrable (fun y => u.grad y j * P j i y) (volume.restrict Q) :=
    (u.grad_memL2 j).integrable_mul
      (((hP j i).continuous.memLp_of_hasCompactSupport (p := 2) (hPc j i)).restrict Q)
  have hJ (j i : Fin d) : Integrable (fun y => u y * D j (P j i) y) (volume.restrict Q) :=
    u.memL2.integrable_mul
      (((contDiff_euclideanCoordDeriv (hP j i) j).continuous.memLp_of_hasCompactSupport (p := 2)
        (hasCompactSupport_euclideanCoordDeriv (hPc j i) j)).restrict Q)
  have hpart (j i : Fin d) :
      (∫ y in Q, u y * D j (P j i) y) = -(∫ y in Q, u.grad y j * P j i y) :=
    u.hasWeakPartialDerivOn j _ (hP j i) (hPc j i) (hPs j i)
  have hrow (y : Vec d) (i j : Fin d) :
      D j (fun x => h.1 x i j) y = -D j (fun x => h.1 x j i) y := by
    have he : (fun x => h.1 x i j) = fun x => -h.1 x j i :=
      funext fun x => congrArg (fun A : Mat d => A j i) (h.2.2.2 x)
    unfold euclideanCoordDeriv
    rw [he, fderiv_fun_neg]
    rfl
  have hdiv (y : Vec d) : ∑ j, ∑ i, D j (P j i) y = -fderiv ℝ ψ y (drift h y) := by
    simp only [P, coord_mul ((hentry _ _).differentiable (by simp))
      ((contDiff_euclideanCoordDeriv hψ _).differentiable (by simp)),
      Finset.sum_add_distrib, skew_hessian_cancel h hψ, add_zero, hrow,
      neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, fderiv_eq_vecDot]
    simp only [vecDot, drift, euclideanGradient, euclideanCoordDeriv, Finset.sum_mul]
  calc
    _ = ∫ y in Q, ∑ j, ∑ i, u.grad y j * P j i y := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change (∑ i, (∑ j, h.1 y i j * u.grad y j) * D i ψ y) = _
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        dsimp only [P]
        ring
    _ = ∑ j, ∑ i, ∫ y in Q, u.grad y j * P j i y := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hI j i))]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hI j i)
    _ = -(∑ j, ∑ i, ∫ y in Q, u y * D j (P j i) y) := by
      simp only [hpart, Finset.sum_neg_distrib, neg_neg]
    _ = -(∫ y in Q, ∑ j, ∑ i, u y * D j (P j i) y) := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hJ j i))]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ (fun i _ => hJ j i)).symm
    _ = _ := by
      simp only [← Finset.mul_sum, hdiv, mul_neg, integral_neg, neg_neg]

/-- On compact interior tests the skew term transfers to the column drift,
and the constant diffusion term transfers to the coordinate Laplacian. -/
theorem weak_equation (hQ : IsOpen Q) (h : SmoothStream d) {ν a : ℝ}
    {f u : Vec d → ℝ} (hu : PathResults.represents Q ν a h.1 f u)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Q) :
    -(ν * ∫ y in Q, u y * euclideanCoordLaplacian ψ y) +
        (∫ y in Q, u y * fderiv ℝ ψ y (drift h y)) =
      ∫ y in Q, (f y - a * u y) * ψ y := by
  obtain ⟨-, -, w, he, hw⟩ := hu
  let μ := volume.restrict Q
  let G (y : Vec d) := vecDot (w.toH1Function.grad y) (euclideanGradient ψ y)
  let H (y : Vec d) := vecDot (matVecMul (h.1 y) (w.toH1Function.grad y)) (euclideanGradient ψ y)
  have hG : Integrable G μ := by
    refine integrable_finsetSum _ fun i _ => (w.toH1Function.grad_memL2 i).integrable_mul (q := 2) ?_
    exact ((contDiff_euclideanCoordDeriv hψ i).continuous.memLp_of_hasCompactSupport (p := 2)
      (hasCompactSupport_euclideanCoordDeriv hc i)).restrict Q
  have hH : Integrable H μ := by
    change Integrable (fun y => ∑ i, (∑ j, h.1 y i j * w.toH1Function.grad y j) * D i ψ y) μ
    simp_rw [Finset.sum_mul, mul_comm (h.1 _ _ _) (w.toH1Function.grad _ _), mul_assoc]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (w.toH1Function.grad_memL2 j).integrable_mul (q := 2) ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp h.2.1.continuous)).mul
      (contDiff_euclideanCoordDeriv hψ i).continuous |>.memLp_of_hasCompactSupport (p := 2)
        (hasCompactSupport_euclideanCoordDeriv hc i).mul_left).restrict Q
  have ht := hw.2 (H10Function.ofContDiff hQ hψ hc hs)
  change (∫ y in Q, vecDot (matVecMul (ν • (1 : Mat d) + h.1 y) (w.toH1Function.grad y))
    (euclideanGradient ψ y)) = ∫ y in Q, (f y - a * w.toH1Function y) * ψ y at ht
  have hOne (p : Vec d) : matVecMul (1 : Mat d) p = p := Matrix.one_mulVec p
  simp only [add_matVecMul, smul_matVecMul, hOne, vecDot_add_left, vecDot_smul_left] at ht
  change (∫ y, ν * G y + H y ∂μ) = _ at ht
  rw [integral_add (hG.const_mul ν) hH, integral_const_mul,
    skew_pairing h w.toH1Function hψ hc hs] at ht
  have hLap := brownian_integral_weak_laplacian w.toH1Function hψ hc hs
  change (∫ y in Q, w.toH1Function y * euclideanCoordLaplacian ψ y) = -(∫ y, G y ∂μ) at hLap
  have hmatch (g : Vec d → ℝ) :
      (∫ y in Q, w.toH1Function y * g y) = ∫ y in Q, u y * g y :=
    integral_congr_ae (he.mono fun y hy => congrArg (· * g y) hy)
  rw [← hmatch (euclideanCoordLaplacian ψ), ← hmatch (fun y => fderiv ℝ ψ y (drift h y)),
    hLap, mul_neg, neg_neg, ht]
  exact integral_congr_ae (he.mono fun y hy => congrArg (fun q => (f y - a * q) * ψ y) hy)

end SpontaneousStochasticity.Deductions.Interior
