module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Gauss.GaussianCoupling
import SpontaneousStochasticity.Brown.Heat
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Gaussian convolution, changes of scale, and uniform smoothing error. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Gauss Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Viscous
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

open Brown

variable {d : ℕ} {R a u : ℝ} {f : Vec d → ℝ}

private def speed : Ioi (0 : ℝ) := ⟨1, one_pos⟩

private theorem scale_integral (hf : Measurable f) (hu : 0 ≤ u) (x : Vec d) :
    heat u f x = ∫ y : Vec d, f (x + Real.sqrt (2*u) • y)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  have he := brownianHeatSemigroup_apply_map speed u.toNNReal (0 : Vec d)
  rw [brownianHeatSemigroup_apply, show brownianVarianceRate speed = 2 by
    apply NNReal.eq; change (2:ℝ) * 1 = 2; norm_num] at he
  simp only [Pi.zero_apply, zero_add, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hu] at he
  unfold heat
  rw [he]
  exact integral_map (by fun_prop : Measurable (fun z : Vec d => Real.sqrt (2*u) • z)).aemeasurable
    (show Measurable (fun y => f (x+y)) from hf.comp (by fun_prop :
      Measurable (fun y : Vec d => x+y))).aestronglyMeasurable

private theorem heat_kernel (hf : Measurable f) (hu : 0 ≤ u) (x : Vec d) :
    heat u f x = ∫ y, f y ∂brownianHeatSemigroup d speed u.toNNReal x := by
  rw [scale_integral hf hu, brownianHeatSemigroup_apply_map, integral_map (by fun_prop)
    hf.aestronglyMeasurable]
  have hv : ((brownianVarianceRate speed * u.toNNReal : ℝ≥0) : ℝ) = 2*u := by
    change 2 * (1:ℝ) * (u.toNNReal : ℝ) = _
    rw [mul_one, Real.coe_toNNReal _ hu]
  rw [hv]

theorem heat_measurable (hf : Measurable f) (hu : 0 ≤ u) : Measurable (heat u f) := by
  rw [funext (heat_kernel hf hu)]
  exact hf.stronglyMeasurable.integral_kernel.measurable

/-- Two successive Gaussian averages double the heat time. -/
theorem heat_double (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : 0 ≤ u) (x : Vec d) :
    heat u (heat u f) x = heat (u + u) f x := by
  have hm := heat_measurable hf hu
  have hi : Integrable f (brownianHeatSemigroup d speed (u.toNNReal + u.toNNReal) x) := by
    rw [brownianHeatSemigroup_apply]
    exact Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  rw [(brownianHeatSemigroup d speed).add] at hi
  rw [heat_kernel hm hu, heat_kernel hf (add_nonneg hu hu), Real.toNNReal_add hu hu,
    (brownianHeatSemigroup d speed).add]
  simp_rw [heat_kernel hf hu]
  symm
  exact Kernel.integral_comp hi

/-- Uniform error in smoothing a Lipschitz observable at a fraction of the
observation length. -/
theorem smooth_error (hd : 0 < d) (hR : 0 < R) (ha : 0 < a) (g : Vec d →ᵇ ℝ)
    (hl : ∀ x y, |g x - g y| ≤ R⁻¹ * euclideanDist x y) (x : Vec d) :
    |g x - heat ((R*a)^2) g x| ≤ Real.sqrt 2 * Real.sqrt d * a := by
  let v : Vec d →ᵇ ℝ := g.compContinuous ⟨fun y => x+y, continuous_const.add continuous_id⟩
  have hv (y z : Vec d) : |v y - v z| ≤ R⁻¹ * euclideanDist y z := by
    change |g (x+y) - g (x+z)| ≤ _
    rw [add_comm x y, add_comm x z, ← euclideanDist_add_right y z x]
    exact hl _ _
  have hh := gaussian_test_scale_compare hd v _ (by positivity) hv 0 (Real.sqrt (2*(R*a)^2))
  rw [scale_integral g.continuous.measurable (sq_nonneg _)]
  simp only [zero_smul, integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  have hx : v 0 = g x := by change g (x + 0) = _; rw [add_zero]
  rw [hx] at hh
  refine hh.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
  field_simp

/-- Rescale a unit test to physical coordinates. -/
@[expose] def rescale (R : ℝ) (g : Vec d →ᵇ ℝ) : Vec d →ᵇ ℝ :=
  g.compContinuous ⟨fun x => R⁻¹ • x, by fun_prop⟩

theorem rescale_lip (hR : 0 < R) (g : Vec d →ᵇ ℝ)
    (hl : ∀ x y, |g x - g y| ≤ euclideanDist x y) (x y : Vec d) :
    |rescale R g x - rescale R g y| ≤ R⁻¹ * euclideanDist x y := by
  have he := hl (R⁻¹ • x) (R⁻¹ • y)
  rw [euclideanDist_smul, abs_of_pos (inv_pos.mpr hR)] at he
  exact he

/-- In spreading coordinates the heat average from zero is integration against the normal law. -/
theorem normal_integral (hR : 0 < R) (g : Vec d →ᵇ ℝ) :
    (∫ x, g x ∂(normal d).toMeasure) = heat (R^2) (rescale R g) 0 := by
  unfold normal
  rw [gaussian_target_test_as_scale, scale_integral (rescale R g).continuous.measurable
    (sq_nonneg _), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hR.le]
  apply integral_congr_ae
  filter_upwards with y
  change g _ = g (R⁻¹ • ((0 : Vec d) + (Real.sqrt 2 * R) • y))
  rw [zero_add, smul_smul, mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]

end

end SpontaneousStochasticity.Sharp.Dyadic
