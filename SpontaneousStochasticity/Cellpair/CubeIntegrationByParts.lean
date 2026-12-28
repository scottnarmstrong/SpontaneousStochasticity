module

public import SpontaneousStochasticity.Cellpair.CubeProductMeasure
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Coordinate integration by parts on a cell with vanishing face terms -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory

private theorem cellpair_int_cubeInterval_mul_deriv {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h₁ : f (cubeCenter Q i - cubeRadius Q) * g (cubeCenter Q i - cubeRadius Q) = 0)
    (h₂ : f (cubeCenter Q i + cubeRadius Q) * g (cubeCenter Q i + cubeRadius Q) = 0) :
    (∫ t, f t * deriv g t ∂cubeIntervalMeasure Q i) =
      -(∫ t, deriv f t * g t ∂cubeIntervalMeasure Q i) := by
  rw [integral_cellpair_cubeIntervalMeasure, integral_cellpair_cubeIntervalMeasure]
  have he : cubeCenter Q i - cubeRadius Q + cubeScaleFactor Q =
      cubeCenter Q i + cubeRadius Q := by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring
  rw [he, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hf.differentiable (by decide) x).hasDerivAt)
    (fun x _ => (hg.differentiable (by decide) x).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable _ _)
    (hg.continuous_deriv_one.intervalIntegrable _ _),
    h₁, h₂, sub_zero, zero_sub, mul_neg]

private theorem cellpair_memLp_one_cube_of_continuous {d : ℕ}
    (Q : Homogenization.TriadicCube d) {f : Vec d → ℝ} (hf : Continuous f) :
    Integrable f (normalizedCubeMeasure Q) := by
  let : Fact (volume (cubeSet Q) < ⊤) := ⟨volume_cubeSet_lt_top Q⟩
  have hK := isCompact_closedBall (cubeCenter Q) (cubeRadius Q)
  exact (hf.continuousOn.integrableOn_compact (μ := volume) hK
    |>.mono_set (cubeSet_subset_closedBall Q)).smul_measure ENNReal.ofReal_ne_top

/-- Coordinatewise integration by parts for smooth cube data when the
boundary product vanishes on the two coordinate hyperplanes. -/
theorem cellpair_integral_cube_mul_coordDeriv {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) {f g : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hl : ∀ x : Vec d, x i = cubeCenter Q i - cubeRadius Q → f x * g x = 0)
    (hr : ∀ x : Vec d, x i = cubeCenter Q i + cubeRadius Q → f x * g x = 0) :
    (∫ x, f x * euclideanCoordDeriv i g x ∂normalizedCubeMeasure Q) =
      -(∫ x, euclideanCoordDeriv i f x * g x ∂normalizedCubeMeasure Q) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let μ := cubeIntervalMeasure Q
    let η := Measure.pi (fun j => μ (i.succAbove j))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm
    have he : MeasurePreserving e ((μ i).prod η) (normalizedCubeMeasure Q) := by
      rw [normalizedCubeMeasure_eq_cellpair_product]
      exact (measurePreserving_piFinSuccAbove μ i).symm
    let A (x : Vec (d + 1)) := f x * euclideanCoordDeriv i g x
    let B (x : Vec (d + 1)) := euclideanCoordDeriv i f x * g x
    have hA : Integrable A (normalizedCubeMeasure Q) := cellpair_memLp_one_cube_of_continuous Q
      (hf.continuous.mul (contDiff_euclideanCoordDeriv hg i).continuous)
    have hB : Integrable B (normalizedCubeMeasure Q) := cellpair_memLp_one_cube_of_continuous Q
      ((contDiff_euclideanCoordDeriv hf i).continuous.mul hg.continuous)
    have hupdate (w : Vec d) (t : ℝ) : Function.update (e (0, w)) i t = e (t, w) := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.update_insertNth]
    have hderiv (F : Vec (d + 1) → ℝ) (hF : Differentiable ℝ F) (w : Vec d) (t : ℝ) :
        deriv (fun s => F (e (s, w))) t = euclideanCoordDeriv i F (e (t, w)) := by
      have hh := ((hF (Function.update (e (0, w)) i t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_update (e (0, w)) i t)).deriv
      simpa only [hupdate, Function.comp_def, euclideanCoordDeriv, basisVec] using hh
    change (∫ x, A x ∂normalizedCubeMeasure Q) = -(∫ x, B x ∂normalizedCubeMeasure Q)
    rw [← he.integral_comp' A, ← he.integral_comp' B]
    change (∫ x, (A ∘ e) x ∂(μ i).prod η) = -(∫ x, (B ∘ e) x ∂(μ i).prod η)
    rw [integral_prod_symm (A ∘ e) (he.integrable_comp_of_integrable hA),
      integral_prod_symm (B ∘ e) (he.integrable_comp_of_integrable hB), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with w
    let F (t : ℝ) := f (e (t, w))
    let G (t : ℝ) := g (e (t, w))
    have hFs : ContDiff ℝ 1 F := by
      have h := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_update 1 (e (0, w)) i)
      simpa only [F, Function.comp_def, hupdate] using h
    have hGs : ContDiff ℝ 1 G := by
      have h := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_update 1 (e (0, w)) i)
      simpa only [G, Function.comp_def, hupdate] using h
    have heq (t : ℝ) : e (t, w) i = t := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same]
    have h := cellpair_int_cubeInterval_mul_deriv Q i hFs hGs
      (hl _ (heq _)) (hr _ (heq _))
    simpa only [F, G, hderiv f (hf.differentiable (by simp)),
      hderiv g (hg.differentiable (by simp)), A, B, Function.comp_def] using h

end SpontaneousStochasticity.Cellpair
