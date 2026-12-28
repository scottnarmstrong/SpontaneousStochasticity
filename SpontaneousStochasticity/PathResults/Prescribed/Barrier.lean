module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Prescribed.Maximum
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds

/-! # An expanding polynomial barrier for the heat equation on a unit cube -/

public section

namespace SpontaneousStochasticity.PathResults.Prescribed

open Homogenization Set
open SpontaneousStochasticity.Classical (openCube_eq_supBall closure_openCube_eq_supClosedBall)

noncomputable section

variable {d : ℕ}

private def q (z : Vec d) (t : ℝ) (x : Vec d) :=
  1/4096 + t/16 - euclideanSqDist x z

private def decay (d : ℕ) : ℝ := 1024 * (24 * (d : ℝ) + 13)^2

private def barrier (z : Vec d) (t : ℝ) (x : Vec d) :=
  Real.exp (-decay d * t) * q z t x ^ 3

private theorem smooth_q (z : Vec d) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (q z t) :=
  contDiff_const.sub (contDiff_euclideanSqDist_left z)

private theorem deriv_q (z : Vec d) (t : ℝ) (i : Fin d) (x : Vec d) :
    fderiv ℝ (q z t) x (basisVec i) = -2 * (x i - z i) := by
  unfold q
  rw [fderiv_fun_sub (differentiableAt_const _)
    ((contDiff_euclideanSqDist_left z).differentiable (by simp) x)]
  simp [fderiv_euclideanSqDist_apply_basisVec]

private theorem second_cubic (z : Vec d) (t A : ℝ) (i : Fin d) (x : Vec d) :
    euclideanCoordSecondDeriv i i (fun y => A * q z t y ^ 3) x =
      A * q z t x * (24 * (x i - z i)^2 - 6 * q z t x) := by
  have hd := (smooth_q z t).differentiable (by simp)
  have he : euclideanCoordDeriv i (fun y => A * q z t y ^ 3) =
      fun y => (-6 * A) * (q z t y ^ 2 * (y i - z i)) := by
    funext y
    unfold euclideanCoordDeriv
    rw [fderiv_const_mul (show DifferentiableAt ℝ (fun w => q z t w ^ 3) y from (hd y).pow 3), fderiv_fun_pow 3 (hd y)]
    norm_num [deriv_q]
    ring
  have hp : DifferentiableAt ℝ (fun y : Vec d => y i) x := by fun_prop
  have hpi : fderiv ℝ (fun y : Vec d => y i) x (basisVec i) = 1 := by
    have hu := ContinuousLinearMap.fderiv (𝕜 := ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (x := x)
    change fderiv ℝ (fun y : Vec d => y i) x = _ at hu
    rw [hu]
    simp [basisVec]
  unfold euclideanCoordSecondDeriv
  have h2 : DifferentiableAt ℝ (fun w => q z t w ^ 2) x := (hd x).pow 2
  have hm : DifferentiableAt ℝ (fun w => q z t w ^ 2 * (w i - z i)) x :=
    h2.mul (hp.sub_const _)
  rw [he, fderiv_const_mul hm,
    fderiv_fun_mul h2 (hp.sub_const _), fderiv_fun_pow 2 (hd x),
    fderiv_fun_sub hp (differentiableAt_const _)]
  norm_num [hpi, deriv_q]
  ring

private theorem lap_barrier (z : Vec d) (t : ℝ) (x : Vec d) :
    euclideanCoordLaplacian (barrier z t) x =
      Real.exp (-decay d * t) * q z t x * (24 * euclideanSqDist x z - d * (6 * q z t x)) := by
  have h : euclideanSqDist x z = ∑ i, (x i - z i)^2 := by
    simp [euclideanSqDist, vecNormSq, vecDot, sq]
  unfold euclideanCoordLaplacian barrier
  simp only [second_cubic, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  ring

private theorem residual {a r u t : ℝ} (ha : a ∈ Icc (1/2 : ℝ) 4) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (he : u = 1/4096 + t/16 - r) :
    -decay d * u^2 + 3/16*u ≤ a * (24*r - d * (6*u)) := by
  have hd : 0 ≤ (d : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  unfold decay
  linarith only [sq_nonneg (32 * (24 * (d : ℝ) + 13) * u - 1/64),
    mul_le_mul_of_nonneg_right ha.1 hr, mul_le_mul_of_nonneg_right ha.2 hd, he, ht, hu]

private theorem barrier_subsolution (z : Vec d) {a t : ℝ} (ha : a ∈ Icc (1/2 : ℝ) 4)
    (ht : 0 ≤ t) (x : Vec d) (hp : 0 < barrier z t x) :
    ∃ v, HasDerivAt (fun s => barrier z s x) v t ∧
      v ≤ a * euclideanCoordLaplacian (barrier z t) x := by
  have hq : 0 ≤ q z t x := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Odd.pow_nonpos (by decide : Odd 3) h.le))) hp
  have hq' : HasDerivAt (fun s => q z s x) (1/16) t :=
    (((hasDerivAt_id' t).div_const 16).const_add (1/4096)).sub_const _
  have hA := ((hasDerivAt_id' t).const_mul (-decay d)).exp
  refine ⟨_, hA.mul (hq'.pow 3), ?_⟩
  rw [lap_barrier]
  have h := mul_le_mul_of_nonneg_left
    (residual (d := d) ha ht (euclideanSqDist_nonneg x z) hq rfl)
    (mul_nonneg (Real.exp_pos (-decay d * t)).le hq)
  norm_num at h ⊢
  linarith only [h]

theorem inside {x y z : Vec d} (hz : euclideanDist y z ≤ 1/8)
    (hx : euclideanDist x z ≤ 1/3) : x ∈ openCube y 1 := by
  rw [openCube_eq_supBall y zero_lt_one, Metric.mem_ball, dist_eq_norm]
  have h : euclideanDist x y ≤ euclideanDist x z + euclideanDist y z := by
    simp only [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
    exact dist_triangle_right _ _ _
  have h' : ‖x - y‖ ≤ euclideanDist x y :=
    (HilbertVec.norm_le_norm_ofVec _).trans_eq (euclideanNorm_eq_norm_ofVec _).symm
  linarith

/-- A unit plateau on the small ball gives a uniform positive lower bound
at every point within distance 5/32 of its center after one normalized step. -/
theorem heat_lower (heat : dirichletHeatStmt) (d : ℕ) (hd : 2 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ ∀ (y z : Vec d), euclideanDist y z ≤ 1/8 →
      ∀ f, smoothTest (openCube y 1) f → (∀ w, 0 ≤ (f w).re) →
      (∀ w, euclideanDist w z ≤ 1/64 → (f w).re = 1) →
      ∀ a ∈ Icc (1/2 : ℝ) 4, ∀ x ∈ openCube y 1, euclideanDist x z ≤ 5/32 →
        p ≤ (dirichletHeat y 1 a f 1 x).re := by
  refine ⟨Real.exp (-decay d) * (1/32)^3, by positivity, ?_⟩
  intro y z hz f hf h0 h1 a ha x hx hxz
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  let Q := openCube y 1
  let U := dirichletHeat y 1 a f
  let H := fun t w => (U t w).re
  obtain ⟨hi, _, hs, _, _, hk⟩ := heat d hd y 1 a zero_lt_one ha' f hf
  obtain ⟨hcont, hrest⟩ := hk 0
  have ho : IsOpen Q := by rw [show Q = _ from openCube_eq_supBall y zero_lt_one]; exact Metric.isOpen_ball
  have hc : IsCompact (closure Q) := by
    rw [show closure Q = _ from closure_openCube_eq_supClosedBall y zero_lt_one]
    exact isCompact_closedBall _ _
  have hb : barrier z 1 x ≤ H 1 x := by
    apply compare_positive (B := barrier z) ho hc ha' _ _ _ _ _ _ x hx
    · exact (Complex.continuous_re.comp_continuousOn hcont).mono
        (fun _ h => ⟨h.1.1, h.2⟩)
    · have hq := (continuous_euclideanSqDist_left z).comp
        (continuous_snd (X := ℝ) (Y := Vec d))
      unfold Function.uncurry barrier q
      fun_prop
    · intro w hw
      change max 0 (barrier z 0 w) ≤ (dirichletHeat y 1 a f 0 w).re
      rw [hi hw]
      refine max_le (h0 _) ?_
      by_cases hwz : euclideanDist w z ≤ 1/64
      · rw [h1 w hwz]
        simp only [barrier, mul_zero, Real.exp_zero, one_mul]
        exact (pow_le_pow_left₀ (by
          unfold q
          rw [euclideanSqDist_eq_euclideanDist_sq]
          nlinarith [show 0 ≤ euclideanDist w z from euclideanNorm_nonneg _])
          (show q z 0 w ≤ 1 by unfold q; linarith [euclideanSqDist_nonneg w z]) 3).trans_eq
            (one_pow _)
      · have hq : q z 0 w ≤ 0 := by
          unfold q
          rw [euclideanSqDist_eq_euclideanDist_sq]
          nlinarith [lt_of_not_ge hwz]
        exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (Odd.pow_nonpos (by decide : Odd 3) hq)).trans (h0 _)
    · intro t ht w hw hn
      have hwz := lt_of_not_ge (fun h => hn (inside hz h))
      have hq : q z t w ≤ 0 := by
        unfold q
        rw [euclideanSqDist_eq_euclideanDist_sq]
        nlinarith [ht.2]
      have hzero : U t w = 0 := (hrest t ht.1).2.1 w hw hn
      change max 0 (barrier z t w) ≤ (U t w).re
      rw [hzero, Complex.zero_re]
      exact max_le le_rfl (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (Odd.pow_nonpos (by decide : Odd 3) hq))
    · intro t ht
      refine ⟨Complex.reCLM.contDiff.comp (hs t ht.1.le), ?_⟩
      intro w hw
      have hder : HasDerivAt (fun s => U s w) ((a : ℂ) * lap (U t) w) t :=
        ((hrest t ht.1.le).2.2.2.1 w (subset_closure hw)).hasDerivAt (Ici_mem_nhds ht.1)
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, lap, Complex.add_re, Complex.I_re, mul_zero, add_zero,
        Function.comp_def] using hr
    · exact fun t ht => ⟨contDiff_const.mul ((smooth_q z t).pow 3),
        fun w _ => barrier_subsolution z ha ht.1.le w⟩
  refine le_trans ?_ hb
  unfold barrier
  rw [mul_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (by norm_num)
  unfold q
  rw [euclideanSqDist_eq_euclideanDist_sq]
  nlinarith [show 0 ≤ euclideanDist x z from euclideanNorm_nonneg _]

end

end SpontaneousStochasticity.PathResults.Prescribed
