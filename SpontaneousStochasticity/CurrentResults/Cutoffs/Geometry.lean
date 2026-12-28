module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! # A containing cube and the Euclidean Lipschitz bound for a cutoff -/

public section

namespace SpontaneousStochasticity.CurrentResults.Cutoffs

open Homogenization TopologicalSpace
open scoped Distributions

variable {d : ℕ} {G : Opens (Vec d)}

private theorem cube_mono {m n : ℕ+} (h : m.val ≤ n.val) :
    (triadicCube d m : Set (Vec d)) ⊆ (triadicCube d n : Set (Vec d)) := by
  change openCube (0 : Vec d) ((3 : ℝ) ^ m.val) ⊆ openCube 0 ((3 : ℝ) ^ n.val)
  rw [Classical.openCube_eq_supBall 0 (by positivity),
    Classical.openCube_eq_supBall 0 (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by norm_num))

/-- The first triadic cube wider than the ball's diameter, intersected with
the ambient domain, has side at most six times the radius. -/
theorem containing_cube (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ζ : 𝓓(G, ℝ))
    (hs : ∀ x ∈ tsupport (⇑ζ), ‖HilbertVec.ofVec x‖ < ρ) :
    ∃ M : ℕ+, tsupport (⇑ζ) ⊆ (triadicCube d M : Set (Vec d)) ∧
      (triadicCube d M : Set (Vec d)) ⊆ (G : Set (Vec d)) ∧ (3 : ℝ) ^ M.val ≤ 6 * ρ := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ 2 * ρ by linarith) (show (1 : ℝ) < 3 by norm_num)
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hm : (3 : ℝ) ^ m.val ≤ 6 * ρ := by
    change (3 : ℝ) ^ (n + 1) ≤ _
    rw [pow_succ]
    linarith only [hlo]
  have hsub : tsupport (⇑ζ) ⊆ (triadicCube d m : Set (Vec d)) := by
    intro x hx
    change x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))
    rw [Classical.openCube_eq_supBall 0 (by positivity), Metric.mem_ball, dist_zero_right]
    exact ((HilbertVec.norm_le_norm_ofVec x).trans_lt (hs x hx)).trans (by linarith only [hhi])
  rcases hG with h | ⟨l, h⟩
  · exact ⟨m, hsub, by rw [h]; exact Set.subset_univ _, hm⟩
  rcases le_total m.val l.val with hml | hlm
  · exact ⟨m, hsub, by rw [h]; exact cube_mono hml, hm⟩
  exact ⟨l, by rw [← h]; exact ζ.tsupport_subset, by rw [h],
    (pow_le_pow_right₀ (by norm_num) hlm).trans hm⟩

private theorem linear_bound (T : Vec d →L[ℝ] ℝ) (v : HilbertVec d) :
    ‖T v.toVec‖ ≤ ‖HilbertVec.ofVec (fun i => T (basisVec i))‖ * ‖v‖ := by
  have he : (∑ i, v i • basisVec i) = v.toVec := by
    funext j
    simp [Finset.sum_apply, basisVec_apply, mul_ite, HilbertVec.toVec]
  have h : T v.toVec = inner ℝ v (HilbertVec.ofVec (fun i => T (basisVec i))) := by
    rw [← he, map_sum, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    simp only [map_smul, smul_eq_mul, vecDot, HilbertVec.toVec]
  rw [h, mul_comm]
  exact norm_inner_le_norm _ _

/-- A Euclidean gradient bound controls the cutoff in the metric of the
Fourier transform, with the same constant. -/
theorem cutoff_lipschitz (ζ : 𝓓(G, ℝ)) {B : ℝ}
    (hB : ∀ x, ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑ζ) x (basisVec i))‖ ≤ B)
    (x y : HilbertVec d) :
    ‖ζ (WithLp.ofLp y) - ζ (WithLp.ofLp x)‖ ≤ B * ‖y - x‖ ^ (1 : ℝ) := by
  let e := HilbertVec.continuousLinearEquivVec d
  have hd := ζ.contDiff.differentiable (by simp)
  have he (z : HilbertVec d) : ‖fderiv ℝ (ζ ∘ e) z‖ ≤ B := by
    rw [fderiv_comp z (hd (e z)) (e.differentiable z), e.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hB 0)) fun v => ?_
    exact (linear_bound (fderiv ℝ (⇑ζ) (e z)) v).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  rw [Real.rpow_one]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd.comp e.differentiable) z) (fun z _ => he z)
    (Set.mem_univ x) (Set.mem_univ y)

end SpontaneousStochasticity.CurrentResults.Cutoffs
