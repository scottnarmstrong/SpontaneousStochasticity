module

public import SpontaneousStochasticity.Modulus.ShellGrowth
import SpontaneousStochasticity.Modulus.Geometric
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! # Dimension-independent shell increment estimates -/

public section

namespace SpontaneousStochasticity.Modulus

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

private noncomputable def euclideanMatrix :
    Mat d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

private theorem matrixOperatorNorm_eq (M : Mat d) : matrixOperatorNorm M = ‖euclideanMatrix M‖ :=
  rfl

private theorem matrixOperatorNorm_sub_bound (M N : Mat d) :
    matrixOperatorNorm (M - N) ≤ matrixOperatorNorm M + matrixOperatorNorm N := by
  simp only [matrixOperatorNorm_eq, map_sub]
  exact norm_sub_le _ _

/-- Summation in the Euclidean operator norm, for series written in the
ambient matrix topology. -/
theorem matrixOperatorNorm_tsum_bound {ι : Type*} {f : ι → Mat d}
    (hf : Summable (fun n => matrixOperatorNorm (f n))) :
    matrixOperatorNorm (∑' n, f n) ≤ ∑' n, matrixOperatorNorm (f n) := by
  have hs : Summable f := hf.of_norm_bounded fun n =>
    Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm (f n)
  simp only [matrixOperatorNorm_eq] at hf ⊢
  rw [euclideanMatrix.map_tsum hs]
  exact norm_tsum_le_tsum_norm hf

private theorem euclideanMatrix_deriv_le (D : ShellField.MatrixDerivative d) :
    ‖euclideanMatrix.comp (D.comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d => ℝ)).toContinuousLinearMap)‖ ≤ ShellField.matrixDerivativeNorm D := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ShellField.matrixDerivativeNorm_nonneg _) ?_
  intro v
  change ‖euclideanMatrix (D v.ofLp)‖ ≤ ShellField.matrixDerivativeNorm D * ‖v‖
  rw [← matrixOperatorNorm_eq]
  exact Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm
    D v.ofLp

private theorem shell_increment_deriv (q : ShellField d) {R K : ℝ} {x y : Vec d}
    (hx : vecNorm x < R) (hy : vecNorm y < R)
    (h : ∀ z, vecNorm z < R → ShellField.matrixDerivativeNorm (q.deriv z) ≤ K) :
    matrixOperatorNorm (q x - q y) ≤ K * vecNorm (x - y) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let f : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) := fun v => euclideanMatrix (q (e v))
  have hdiff (v : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt f (euclideanMatrix.comp ((q.deriv (e v)).comp e.toContinuousLinearMap)) v :=
    euclideanMatrix.hasFDerivAt.comp v
      ((q.hasFDerivAt (e v)).comp v e.toContinuousLinearMap.hasFDerivAt)
  have hbound (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ Metric.ball 0 R) :
      ‖euclideanMatrix.comp ((q.deriv (e v)).comp e.toContinuousLinearMap)‖ ≤ K := by
    refine (euclideanMatrix_deriv_le _).trans (h (e v) ?_)
    change ‖v‖ < R
    rwa [Metric.mem_ball, dist_zero_right] at hv
  have hm := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ => (hdiff v).hasFDerivWithinAt) hbound
    (show (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R by
      rwa [Metric.mem_ball, dist_zero_right])
    (show (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R by
      rwa [Metric.mem_ball, dist_zero_right])
  change ‖euclideanMatrix (q x) - euclideanMatrix (q y)‖ ≤ K * vecNorm (x - y) at hm
  rw [matrixOperatorNorm_eq, map_sub]
  exact hm

/-- Sum of the operator norms of all shell increments, with a split at scale
`3^N`. The bound also controls any subsum of the increments. -/
theorem shell_increments_summable {gamma : ℝ} (hg : 0 < gamma) (hg₁ : gamma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : ShellSequence d) (A : ℝ), omegaRegWitness j gamma A →
      ∀ {R : ℝ}, 1 ≤ R → ∀ {x y : Vec d}, vecNorm x < R → vecNorm y < R →
      ∀ {r : ℝ}, vecNorm (x - y) ≤ r → ∀ N : ℤ, r ≤ (3 : ℝ) ^ (N : ℝ) →
      Summable (fun n : ℤ => matrixOperatorNorm (j n x - j n y)) ∧
        (∑' n : ℤ, matrixOperatorNorm (j n x - j n y)) ≤
          C * A * Real.sqrt (2 + Real.logb 2 R + N.natAbs) * (3 : ℝ) ^ (gamma * (N : ℝ)) := by
  obtain ⟨C, hC, hsum⟩ := sum_shell_increments hg hg₁
  refine ⟨C, hC, ?_⟩
  intro d j A hA R hR x y hx hy r hr N hrN
  have hell : 1 ≤ 2 + Real.logb 2 R := by
    linarith only [Real.logb_nonneg one_lt_two hR]
  refine hsum hA.1 hell ((vecNorm_nonneg _).trans hr) N hrN _
    (fun n => matrixOperatorNorm_nonneg _) (fun n => ?_) (fun n => ?_)
  · refine (matrixOperatorNorm_sub_bound _ _).trans
      ((add_le_add (shell_value_deriv_bound hA hR n hx).1
        (shell_value_deriv_bound hA hR n hy).1).trans_eq ?_)
    ring
  · have hb := shell_increment_deriv (j n) hx hy
      (fun z hz => (shell_value_deriv_bound hA hR n hz).2)
    have hA₀ := hA.1
    exact hb.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end SpontaneousStochasticity.Modulus
