module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Smooth cubical cutoffs with near-optimal gradient bounds -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open ContinuousLinearMap
open scoped NNReal Convolution Topology

variable {d : ℕ}

private theorem containment_gradient_le_opNorm (T : Vec d →L[ℝ] ℝ) :
    vecNorm (fun i => T (basisVec i)) ≤ ‖T‖ := by
  let g : Vec d := fun i => T (basisVec i)
  have heval : T g = vecNormSq g := by
    calc
      T g = ∑ i : Fin d, g i • T (fun j => if i = j then 1 else 0) := LinearMap.pi_apply_eq_sum_univ T.toLinearMap g
      _ = vecNormSq g := by
        unfold vecNormSq
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (g i * ·) (congrArg T (by ext j; simp only [basisVec_apply, eq_comm (a := i) (b := j)]))
  have hnorm : ‖g‖ ≤ vecNorm g := by
    apply (pi_norm_le_iff_of_nonneg (vecNorm_nonneg g)).2
    intro i
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (vecNorm_nonneg g)).1
    rw [sq_abs, vecNorm_sq_eq_vecNormSq, pow_two]
    unfold vecNormSq vecDot
    exact Finset.single_le_sum (f := fun j => g j * g j) (fun j _ => mul_self_nonneg (g j))
      (Finset.mem_univ i)
  have h := (T.le_opNorm g).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg T))
  rw [heval, Real.norm_of_nonneg (vecNormSq_nonneg g), ← vecNorm_sq_eq_vecNormSq] at h
  rcases (vecNorm_nonneg g).eq_or_lt with hg | hg
  · rw [← hg]
    exact norm_nonneg T
  · change vecNorm g ≤ ‖T‖
    exact (mul_le_mul_iff_left₀ hg).1 (by simpa only [pow_two] using h)

private theorem containment_lipschitz_convolution {g : Vec d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (φ : ContDiffBump (0 : Vec d)) :
    LipschitzWith K (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) := by
  let f := φ.normed (volume : Measure (Vec d))
  have hf : Continuous f := (φ.contDiff_normed : ContDiff ℝ 1 f).continuous
  have hc : HasCompactSupport f := φ.hasCompactSupport_normed
  have hgi (x : Vec d) : Integrable (fun t => f t * g (x - t)) := by
    exact (hf.mul (hg.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hc.mul_right
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫ t, f t * g (x - t)) - (∫ t, f t * g (y - t))| ≤ _
  rw [← integral_sub (hgi x) (hgi y), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : Integrable (fun t => f t * ((K : ℝ) * dist x y)) :=
    (hf.integrable_of_hasCompactSupport hc).mul_const _
  calc
    (∫ t, ‖f t * g (x - t) - f t * g (y - t)‖) ≤
        ∫ t, f t * ((K : ℝ) * dist x y) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hb
      filter_upwards with t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs, ← Real.dist_eq]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [dist_sub_right] using hg.dist_le_mul (x - t) (y - t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

private theorem containment_smooth_plateau_of_lipschitz {g : Vec d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ LipschitzWith K η ∧
      ∀ x, (∀ y ∈ Metric.ball x ε, g y = g x) → η x = g x := by
  let φ : ContDiffBump (0 : Vec d) := ⟨ε / 2, ε, half_pos hε, by linarith⟩
  let η := φ.normed volume ⋆[lsmul ℝ ℝ, volume] g
  refine ⟨η, ?_, containment_lipschitz_convolution hg φ, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.continuous.locallyIntegrable
  · exact fun _ hx => φ.normed_convolution_eq_right hx

/-- A smooth cutoff equal to one on the smaller cube and supported inside the
larger cube. Its Euclidean gradient has norm at most any prescribed bound
strictly larger than the reciprocal of the radial gap. -/
theorem containment_exists_sharp_cube_cutoff (z : Vec d) {s t : ℝ}
    (hs : 0 < s) {K : ℝ≥0} (hK : 1 < (K : ℝ) * ((t - s) / 2)) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ openCube z t ∧ (∀ x ∈ openCube z s, η x = 1) ∧
      (∀ x, vecNormSq (fun i => (fderiv ℝ η x) (basisVec i)) ≤ (K : ℝ) ^ 2) := by
  have hK0 : 0 < (K : ℝ) := by
    by_contra! h
    have hz : (K : ℝ) = 0 := le_antisymm h K.coe_nonneg
    exact (by simpa only [hz, zero_mul] using hK : (1 : ℝ) < 0).not_ge zero_le_one
  have hgap : 1 / (K : ℝ) < (t - s) / 2 := by
    apply (div_lt_iff₀ hK0).2
    rwa [mul_comm]
  let ε := ((t - s) / 2 - 1 / (K : ℝ)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ht : 0 < t := by linarith [one_div_pos.mpr hK0]
  let b := s / 2 + ε + 1 / (K : ℝ)
  let g (x : Vec d) := max 0 (min 1 ((K : ℝ) * (b - dist x z)))
  have hgLip : LipschitzWith K g := by
    have hlip : LipschitzWith K (fun x : Vec d => (K : ℝ) * (b - dist x z)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      rw [show b - dist x z - (b - dist y z) = dist y z - dist x z by ring, ← Real.dist_eq]
      simpa only [NNReal.coe_one, one_mul, dist_comm x y] using
        (LipschitzWith.dist_left z).dist_le_mul y x
    simpa only [zero_max] using (LipschitzWith.const 0).max ((LipschitzWith.const 1).min hlip)
  have hgOne : ∀ x, dist x z ≤ s / 2 + ε → g x = 1 := by
    intro x hx
    have h : 1 ≤ (K : ℝ) * (b - dist x z) := by
      have hd : 1 / (K : ℝ) ≤ b - dist x z := by dsimp [b]; linarith
      simpa only [mul_comm] using (div_le_iff₀ hK0).1 hd
    exact (congrArg (max 0) (min_eq_left h)).trans (max_eq_right zero_le_one)
  have hgZero : ∀ x, b ≤ dist x z → g x = 0 := by
    intro x hx
    exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos K.coe_nonneg
      (sub_nonpos.mpr hx)))
  obtain ⟨η, hη, hηLip, hplateau⟩ := containment_smooth_plateau_of_lipschitz hgLip hε
  have hzero (x : Vec d) (hx : b + ε ≤ dist x z) : η x = 0 := by
    have hgx := hgZero x (by linarith)
    rw [hplateau x ?_, hgx]
    intro y hy
    rw [hgZero y ?_, hgx]
    have hy' := Metric.mem_ball.mp hy
    have hd := dist_triangle x y z
    rw [dist_comm x y] at hd
    linarith
  have hsupp : tsupport η ⊆ Metric.closedBall z (b + ε) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    exact Metric.mem_closedBall.mpr (le_of_not_gt fun h => hx (hzero x h.le))
  refine ⟨η, hη, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsupp,
      ?_, ?_, ?_⟩
  · rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z ht]
    exact hsupp.trans (Metric.closedBall_subset_ball (by dsimp [b, ε]; linarith))
  · intro x hx
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hs] at hx
    have hx' := Metric.mem_ball.mp hx
    have hgx := hgOne x (by linarith)
    rw [hplateau x ?_, hgx]
    intro y hy
    rw [hgOne y ?_, hgx]
    have hy' := Metric.mem_ball.mp hy
    linarith [dist_triangle y x z]
  · intro x
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _)
      ((containment_gradient_le_opNorm _).trans (norm_fderiv_le_of_lipschitz ℝ hηLip)) 2

end SpontaneousStochasticity.Contain
