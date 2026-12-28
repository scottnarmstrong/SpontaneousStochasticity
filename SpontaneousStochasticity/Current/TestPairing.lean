module

public import SpontaneousStochasticity.Interfaces.Current
public import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalSmoothTest
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Gradient and residual pairings on the current tests -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Homogenization
open Filter MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

/-- Scalar integration against a fixed square-integrable test is continuous
on the potential or source space. -/
theorem current_pairing_tendsto {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {u : ScalarL2 U} {v : ℕ → ScalarL2 U} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => ∫ x in U, v n x * f x) atTop (𝓝 (∫ x in U, u x * f x)) := by
  let test := hf.toLp f
  have he (z : ScalarL2 U) : inner ℝ z test = ∫ x in U, z x * f x := by
    refine (L2.inner_def z test).trans (integral_congr_ae ?_)
    filter_upwards [hf.coeFn_toLp] with x hx
    change inner ℝ (z x) (test x) = _
    rw [Real.inner_apply, hx]
  have hh : Tendsto (fun n => inner ℝ (v n) test) atTop (𝓝 (inner ℝ u test)) :=
    hv.inner tendsto_const_nhds
  simpa only [he] using hh

/-- The potential representative can be used in the test pairing. -/
theorem current_potential_pairing_tendsto {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {u : ScalarL2 U} {v : ℕ → H1Function U}
    (hv : Tendsto (fun n => (v n).toScalarL2) atTop (𝓝 u)) :
    Tendsto (fun n => ∫ x in U, (v n).toFun x * f x) atTop (𝓝 (∫ x in U, u x * f x)) :=
  (current_pairing_tendsto hf hv).congr fun n =>
    integral_congr_ae ((v n).coeFn_toScalarL2.mono fun x hx => congrArg (· * f x) hx)

/-- Smooth compactly supported vector tests admit integration by parts in
each coordinate, so their gradient pairings converge under scalar strong convergence. -/
theorem current_smooth_gradient_pairing_tendsto (hU : MeasurableSet U)
    {G : Vec d → Vec d}
    (hG : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x i) ∧
      HasCompactSupport (fun x => G x i))
    {v : ℕ → H10Function U} {u : ScalarL2 U}
    (hv : Tendsto (fun n => (v n).toH1Function.toScalarL2) atTop (𝓝 u)) :
    Tendsto (fun n => ∫ x in U, vecDot ((v n).toH1Function.grad x) (G x)) atTop
      (𝓝 (-(∫ x in U, u x * ∑ i : Fin d, fderiv ℝ (fun y => G y i) x (basisVec i)))) := by
  let g (i : Fin d) (x : Vec d) := fderiv ℝ (fun y => G y i) x (basisVec i)
  have hg (i : Fin d) : MemLp (g i) 2 (volume.restrict U) :=
    (((hG i).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hG i).2.fderiv_apply (𝕜 := ℝ) (basisVec i))
  have hGi (i : Fin d) : MemLp (fun x => G x i) 2 (volume.restrict U) :=
    (hG i).1.continuous.memLp_of_hasCompactSupport (hG i).2
  have htest (n : ℕ) :
      (∫ x in U, vecDot ((v n).toH1Function.grad x) (G x)) =
        -(∫ x in U, (v n).toH1Function.toFun x * ∑ i, g i x) := by
    rw [show (fun x => vecDot ((v n).toH1Function.grad x) (G x)) =
      (fun x => ∑ i : Fin d, (v n).toH1Function.grad x i * G x i) from rfl,
      integral_finsetSum Finset.univ
        (f := fun i x => (v n).toH1Function.grad x i * G x i)
        (fun i _ => ((v n).toH1Function.gradMemL2 i).integrable_mul (hGi i))]
    have hpart (i : Fin d) : (∫ x in U, (v n).toH1Function.grad x i * G x i) =
        -(∫ x in U, (v n).toH1Function.toFun x * g i x) :=
      current_pair_weak_derivative hU (v n) i (hG i).1 (hG i).2
    simp_rw [hpart]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum Finset.univ
      (f := fun i x => (v n).toH1Function.toFun x * g i x)
      (fun i _ => (v n).toH1Function.memL2.integrable_mul (hg i))]
    exact integral_congr_ae (Eventually.of_forall fun x => (Finset.mul_sum _ _ _).symm)
  simp_rw [htest]
  have hgSum : MemLp (fun x => ∑ i, g i x) 2 (volume.restrict U) := by
    convert memLp_finsetSum' Finset.univ (fun i _ => hg i) using 1
    funext x
    exact (Finset.sum_apply x Finset.univ g).symm
  exact (current_potential_pairing_tendsto hgSum hv).neg

/-- The gradient pairing of a difference of square-integrable tests. -/
theorem current_gradient_pairing_sub (v : H1Function U) (G W : Vec d → Vec d)
    (hG : ∀ i : Fin d, MemLp (fun x => G x i) 2 (volume.restrict U))
    (hW : ∀ i : Fin d, MemLp (fun x => W x i) 2 (volume.restrict U)) :
    (∫ x in U, vecDot (v.grad x) (G x)) - (∫ x in U, vecDot (v.grad x) (W x)) =
      ∫ x in U, vecDot (v.grad x) ((G - W) x) := by
  have hint {F : Vec d → Vec d}
      (hF : ∀ i : Fin d, MemLp (fun x => F x i) 2 (volume.restrict U)) :
      Integrable (fun x => vecDot (v.grad x) (F x)) (volume.restrict U) :=
    integrable_finsetSum _ (fun i _ => (v.gradMemL2 i).integrable_mul (hF i))
  rw [← integral_sub (hint hG) (hint hW)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- When the residual vanishes in L², the actual current
and the stream-gradient pairing have the same limits on smooth tests. -/
theorem current_residual_pairing_tendsto_zero {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (trial : ℕ → DirichletTrial Q)
    (hres : Tendsto (fun n => eLpNorm
      (currentResidual hg j (trial n).1.toH1Function (trial n).2)
      2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0))
    (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Tendsto (fun n =>
      (∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x) -
        (∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x)
          (fun k => anchoredStream hg j x i k * psi x))) atTop (𝓝 0) := by
  let mu := volume.restrict (Q : Set (Vec d))
  let r (n : ℕ) := currentResidual hg j (trial n).1.toH1Function (trial n).2
  let p n := eLpNorm (r n) 2 mu
  have hpsi : MemLp (⇑psi) 2 mu := psi.contDiff.continuous.memLp_of_hasCompactSupport psi.hasCompactSupport
  let test := hpsi.toLp psi
  have hlim : Tendsto (fun n => (p n).toReal * ‖test‖) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => (p n).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hres
    simpa only [zero_mul] using hp.mul_const ‖test‖
  let diff n := (∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x) -
    (∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x)
      (fun k => anchoredStream hg j x i k * psi x))
  change Tendsto diff atTop (𝓝 0)
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hres.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hfin
  have hr : MemLp (r n) 2 mu := hfin
  let projection := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  let rLp := hr.toLp (r n)
  have hj : MemLp (fun x => (trial n).2.1.1 x i) 2 mu :=
    projection.comp_memLp (trial n).2.1.1
  have hri : MemLp (fun x => r n x i) 2 mu := projection.comp_memLp' hr
  have he (x : Vec d) : r n x i * psi x =
      (trial n).2.1.1 x i * psi x - vecDot ((trial n).1.toH1Function.grad x)
        (fun k => anchoredStream hg j x i k * psi x) := by
    change ((trial n).2.1.1 x i -
      matVecMul (anchoredStream hg j x) ((trial n).1.toH1Function.grad x) i) * psi x = _
    rw [sub_mul]
    congr 1
    unfold matVecMul vecDot
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hgrp : Integrable (fun x => vecDot ((trial n).1.toH1Function.grad x)
      (fun k => anchoredStream hg j x i k * psi x)) mu := by
    have hh := (hj.integrable_mul hpsi).sub (hri.integrable_mul hpsi)
    exact hh.congr (Eventually.of_forall fun x => by
      change _ - r n x i * psi x = _
      rw [he]
      exact sub_sub_cancel _ _)
  have heq : inner ℝ (projection.compLpL 2 mu rLp) test = ∫ x in (Q : Set (Vec d)), r n x i * psi x := by
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [projection.coeFn_compLpL rLp, hr.coeFn_toLp, hpsi.coeFn_toLp] with x hx hy hz
    change inner ℝ ((projection.compLpL 2 mu rLp) x) (test x) = _
    rw [Real.inner_apply, hx, hy, hz]
    rfl
  have hdiff : diff n = inner ℝ (projection.compLpL 2 mu rLp) test := by
    calc
      diff n = ∫ x, ((trial n).2.1.1 x i * psi x -
          vecDot ((trial n).1.toH1Function.grad x) (fun k => anchoredStream hg j x i k * psi x)) ∂mu :=
        (integral_sub (f := fun x => (trial n).2.1.1 x i * psi x)
          (hj.integrable_mul hpsi) hgrp).symm
      _ = ∫ x, r n x i * psi x ∂mu := integral_congr_ae (Eventually.of_forall fun x => (he x).symm)
      _ = _ := heq.symm
  rw [hdiff]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    ‖projection.compLpL 2 mu rLp‖ ≤ ‖projection.compLpL 2 mu‖ * ‖rLp‖ :=
      (projection.compLpL 2 mu).le_opNorm _
    _ ≤ ‖rLp‖ := by
      have hp : ‖projection‖ ≤ 1 := by
        refine projection.opNorm_le_bound zero_le_one fun x => ?_
        rw [one_mul]
        exact PiLp.norm_apply_le x i
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((projection.norm_compLpL_le).trans hp) (norm_nonneg rLp)
    _ = _ := Lp.norm_toLp (r n) hr

end SpontaneousStochasticity.Current
