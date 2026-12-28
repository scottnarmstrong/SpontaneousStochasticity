module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Geometry.CubeMetric
import SpontaneousStochasticity.Cellpair.CubeIntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! # The sharp Hessian identity on smooth data vanishing on the face planes -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory

private theorem cellpair_tangent_deriv_eq_zero {d : ℕ} {u : Vec d → ℝ}
    (hu : Differentiable ℝ u) {i j : Fin d} (hij : j ≠ i) {a : ℝ}
    (hzero : ∀ x : Vec d, x i = a → u x = 0) {x : Vec d} (hx : x i = a) :
    euclideanCoordDeriv j u x = 0 := by
  have he (t : ℝ) : Function.update x j t i = a := by
    rw [Function.update_of_ne (Ne.symm hij), hx]
  have hfun : (fun t => u (Function.update x j t)) = 0 := funext fun t => hzero _ (he t)
  have hd := ((hu (Function.update x j (x j))).hasFDerivAt.comp_hasDerivAt (x j)
    (hasDerivAt_update x j (x j))).deriv
  simp only [Function.update_eq_self, Function.comp_def, hfun, deriv_zero] at hd
  exact hd.symm

private theorem cellpair_mixed_hessian_integral_eq {d : ℕ}
    (Q : Homogenization.TriadicCube d) {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hl : ∀ i x, x i = cubeCenter Q i - cubeRadius Q → u x = 0)
    (hr : ∀ i x, x i = cubeCenter Q i + cubeRadius Q → u x = 0)
    (i j : Fin d) :
    (∫ x, (euclideanCoordSecondDeriv i j u x) ^ 2 ∂normalizedCubeMeasure Q) =
      ∫ x, euclideanCoordSecondDeriv i i u x *
        euclideanCoordSecondDeriv j j u x ∂normalizedCubeMeasure Q := by
  by_cases hij : i = j
  · subst j
    simp only [pow_two]
  have huDiff := hu.differentiable (by simp)
  have h1 := cellpair_integral_cube_mul_coordDeriv Q j
    (contDiff_euclideanCoordSecondDeriv hu i j) (contDiff_euclideanCoordDeriv hu i)
    (fun x hx => by rw [cellpair_tangent_deriv_eq_zero huDiff hij (hl j) hx, mul_zero])
    (fun x hx => by rw [cellpair_tangent_deriv_eq_zero huDiff hij (hr j) hx, mul_zero])
  have ht (a : ℝ) (h : ∀ x, x i = a → u x = 0) (x : Vec d) (hx : x i = a) :
      euclideanCoordSecondDeriv j j u x = 0 :=
    cellpair_tangent_deriv_eq_zero ((contDiff_euclideanCoordDeriv hu j).differentiable (by simp))
      (Ne.symm hij) (fun y hy => cellpair_tangent_deriv_eq_zero huDiff (Ne.symm hij) h hy) hx
  have h2 := cellpair_integral_cube_mul_coordDeriv Q i
    (contDiff_euclideanCoordSecondDeriv hu j j) (contDiff_euclideanCoordDeriv hu i)
    (fun x hx => by rw [ht _ (hl i) x hx, zero_mul])
    (fun x hx => by rw [ht _ (hr i) x hx, zero_mul])
  change (∫ x, euclideanCoordSecondDeriv i j u x * euclideanCoordSecondDeriv i j u x
    ∂normalizedCubeMeasure Q) = -(∫ x, euclideanCoordThirdDeriv i j j u x *
      euclideanCoordDeriv i u x ∂normalizedCubeMeasure Q) at h1
  change (∫ x, euclideanCoordSecondDeriv j j u x * euclideanCoordSecondDeriv i i u x
    ∂normalizedCubeMeasure Q) = -(∫ x, euclideanCoordThirdDeriv j j i u x *
      euclideanCoordDeriv i u x ∂normalizedCubeMeasure Q) at h2
  simp_rw [euclideanCoordThirdDeriv_diag_right_comm hu i j] at h1
  rw [← h2] at h1
  simpa only [pow_two, mul_comm (euclideanCoordSecondDeriv i i u _)
    (euclideanCoordSecondDeriv j j u _)] using h1

private theorem cellpair_integrable_cube_coordDeriv_diag_mul {d : ℕ}
    (Q : Homogenization.TriadicCube d) {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Fin d) :
    Integrable (fun x => euclideanCoordSecondDeriv i i u x *
      euclideanCoordSecondDeriv j j u x) (normalizedCubeMeasure Q) := by
  have hcont := (contDiff_euclideanCoordSecondDeriv hu i i).continuous.mul
    (contDiff_euclideanCoordSecondDeriv hu j j).continuous
  have hK := isCompact_closedBall (cubeCenter Q) (cubeRadius Q)
  change Integrable _ (ENNReal.ofReal ((cubeVolume Q)⁻¹) • volume.restrict (cubeSet Q))
  exact (hcont.continuousOn.integrableOn_compact (μ := volume) hK
    |>.mono_set (cubeSet_subset_closedBall Q)).smul_measure ENNReal.ofReal_ne_top

/-- For smooth functions vanishing on the face hyperplanes, the squared
Frobenius Hessian and squared Laplacian have the same integral on the cube. -/
theorem integral_cellpair_smooth_hessian_sq_eq_laplacian_sq {d : ℕ}
    (Q : Homogenization.TriadicCube d) {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hl : ∀ i x, x i = cubeCenter Q i - cubeRadius Q → u x = 0)
    (hr : ∀ i x, x i = cubeCenter Q i + cubeRadius Q → u x = 0) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ x, (euclideanCoordSecondDeriv i j u x) ^ 2 ∂normalizedCubeMeasure Q) =
      ∫ x, (euclideanCoordLaplacian u x) ^ 2 ∂normalizedCubeMeasure Q := by
  simp_rw [cellpair_mixed_hessian_integral_eq Q hu hl hr]
  let f (i j : Fin d) (x : Vec d) :=
    euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x
  have hi (i j : Fin d) : Integrable (f i j) (normalizedCubeMeasure Q) :=
    cellpair_integrable_cube_coordDeriv_diag_mul Q hu i j
  have hinner (i : Fin d) : (∑ j : Fin d, ∫ x, f i j x ∂normalizedCubeMeasure Q) =
      ∫ x, ∑ j : Fin d, f i j x ∂normalizedCubeMeasure Q :=
    (integral_finsetSum Finset.univ (fun j _ => hi i j)).symm
  change (∑ i : Fin d, ∑ j : Fin d, ∫ x, f i j x ∂normalizedCubeMeasure Q) = _
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ (f := fun i x => ∑ j : Fin d, f i j x)
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  congr 1
  funext x
  simp only [euclideanCoordLaplacian, pow_two, Finset.sum_mul_sum, f]

end SpontaneousStochasticity.Cellpair
