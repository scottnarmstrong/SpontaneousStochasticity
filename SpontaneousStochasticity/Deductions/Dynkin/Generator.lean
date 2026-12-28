module

public import SpontaneousStochasticity.Deductions.Dynkin.Paths
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import SpontaneousStochasticity.Deductions.Dynkin.Step

/-! # The uniform generator approximation for the diffusion -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}
local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

/-- The generator acts by the molecular Laplacian and the column drift. -/
@[expose] def generator (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (f : Test) (x : Vec d) : ℝ :=
  ν.val * euclideanCoordLaplacian f x + fderiv ℝ f x (drift h x)

theorem generator_source (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (a : ℝ) (f : Test) (x : Vec d) :
    discountedSource h ν a f x = a * f x - generator h ν f x := by
  have he : euclideanCoordLaplacian f x =
      ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x (basisVec i) := by
    unfold euclideanCoordLaplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [euclideanCoordSecondDeriv_eq_fderiv_fderiv f.contDiff i i x,
      fderiv_clm_apply ((f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
        (differentiableAt_const (basisVec i))]
    simp
  rw [discountedSource, generator, he]
  ring

theorem generator_continuous (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (f : Test) :
    Continuous (generator h ν f) := by
  exact (continuous_const.mul (contDiff_euclideanCoordLaplacian f.contDiff).continuous).add
    ((f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
      (drift_regular h).1.continuous)

theorem generator_bounded (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (f : Test) :
    ∃ B : ℝ, ∀ x, ‖generator h ν f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (drift_regular h).1.continuous.bounded_above_of_compact_support (drift_regular h).2
  obtain ⟨M, hM⟩ := (f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
    |>.bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  obtain ⟨N, hN⟩ := (contDiff_euclideanCoordLaplacian f.contDiff).continuous
    |>.bounded_above_of_compact_support (hasCompactSupport_euclideanCoordLaplacian f.hasCompactSupport)
  refine ⟨ν.val * N + M * B, fun x => ?_⟩
  rw [generator]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_of_nonneg ν.2.le]
    exact mul_le_mul_of_nonneg_left (hN x) ν.2.le
  · exact ((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul (hM x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hM x)))

/-- The expected test increment equals the generator times the time step up
to an error which is little-o of the step, uniformly in the initial point. -/
theorem generator_step {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d}
    {X : ContinuousPath (Vec d) → ContinuousPath (Vec d)} (H : Solution h ν L X)
    (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x,
      ‖(∫ w : W, f (w t) ∂(L x).toMeasure) - f x -
        t.val * generator h ν f x‖ ≤ ε * t := by
  obtain ⟨B, hB⟩ := (drift_regular h).1.continuous.bounded_above_of_compact_support (drift_regular h).2
  obtain ⟨M, hM⟩ := (f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
    |>.bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  obtain ⟨K, hK⟩ := smooth_lipschitz (drift_regular h).1 (drift_regular h).2
  obtain ⟨J, hJ⟩ := smooth_lipschitz
    (f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (f.hasCompactSupport.fderiv ℝ)
  let c (t : ℝ≥0) := ((J : ℝ) * B + M * K) * (spread d ν t + B * t)
  have hc : Continuous c := by
    unfold c
    exact continuous_const.mul ((spread_cont d ν).add (continuous_const.mul continuous_subtype_val))
  have hz : c 0 = 0 := by simp [c, spread_zero]
  have hl : Tendsto c (𝓝[>] 0) (𝓝 0) := hz ▸ hc.continuousAt.continuousWithinAt
  have hlt := hl.eventually_lt_const (show 0 < ε / 2 by positivity)
  filter_upwards [noise_step ν f (show 0 < ε / 2 by positivity), hlt] with t ht hc'
  intro x
  have he : (∫ w : W, f (w t) ∂(L x).toMeasure) =
      ∫ w : W, f (X w t) ∂(Brown.brownianPathLaw ν x).toMeasure := by
    have hm : Continuous (fun w : W => f (w t)) :=
      f.contDiff.continuous.comp (ContinuousPath.continuous_eval t)
    rw [H.law x, integral_map H.meas.aemeasurable hm.aestronglyMeasurable]
  rw [he, generator]
  let A := ∫ w : W, f (X w t) ∂(Brown.brownianPathLaw ν x).toMeasure
  let C := ∫ w : W, f (w t) ∂(Brown.brownianPathLaw ν x).toMeasure
  change ‖A - f x - t.val * (ν.val * euclideanCoordLaplacian f x + fderiv ℝ f x (drift h x))‖ ≤ _
  rw [show A - f x - t.val * (ν.val * euclideanCoordLaplacian f x + fderiv ℝ f x (drift h x)) =
    (A - C - t.val * fderiv ℝ f x (drift h x)) +
      (C - f x - t.val * (ν.val * euclideanCoordLaplacian f x)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (drift_mean_step H f hB hM hK hJ x t) (ht x)).trans ?_)
  calc
    _ = c t * t + ε / 2 * t := by dsimp [c]; ring
    _ ≤ ε / 2 * t + ε / 2 * t := add_le_add (mul_le_mul_of_nonneg_right hc'.le t.coe_nonneg) le_rfl
    _ = _ := by ring

end

end SpontaneousStochasticity.Deductions.Dynkin
