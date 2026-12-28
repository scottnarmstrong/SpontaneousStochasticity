module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The dyadic mollifier and locality of spatial convolution -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory Set Function
open scoped Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def unitBump : ContDiffBump (0 : E) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A fixed smooth nonnegative unit-mass kernel with support strictly inside the unit ball. -/
noncomputable def endpointMollifier : E → ℝ :=
  unitBump.normed volume

/-- The dilation used in §10, with the Jacobian factor in Euclidean dimension `d`. -/
@[expose] noncomputable def dyadicMollifier (n : ℕ) (x : E) : ℝ :=
  (2 : ℝ) ^ (n * d) * endpointMollifier ((2 : ℝ) ^ n • x)

theorem dyadicMollifier_nonneg (n : ℕ) (x : E) :
    0 ≤ dyadicMollifier n x :=
  mul_nonneg (by positivity) (unitBump.nonneg_normed ((2 : ℝ) ^ n • x))

theorem dyadicMollifier_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (dyadicMollifier n : E → ℝ) := by
  have hb : ContDiff ℝ ∞ (endpointMollifier : E → ℝ) := unitBump.contDiff_normed
  have hs : ContDiff ℝ ∞ (fun x : E => (2 : ℝ) ^ n • x) := by fun_prop
  exact contDiff_const.mul (hb.comp hs)

theorem dyadicMollifier_eq_zero (n : ℕ) {x : E} (hx : (2 : ℝ)⁻¹ ^ n ≤ ‖x‖) :
    dyadicMollifier n x = 0 := by
  have hout : (2 : ℝ) ^ n • x ∉ Metric.ball (0 : E) (unitBump (d := d)).rOut := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    change ¬ (2 : ℝ) ^ n * ‖x‖ < 1 / 2
    have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ (2 : ℝ) ^ n by positivity)
    rw [inv_pow, mul_inv_cancel₀ (by positivity)] at hh
    linarith
  rw [← unitBump.support_normed_eq (μ := volume)] at hout
  exact mul_eq_zero_of_right _ (notMem_support.mp hout)

theorem integral_dyadicMollifier (n : ℕ) :
    ∫ x : E, dyadicMollifier n x ∂volume = 1 := by
  simp only [dyadicMollifier, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := by positivity),
    finrank_euclideanSpace_fin, show (∫ x : E, endpointMollifier x ∂volume) = 1 from
      unitBump.integral_normed, smul_eq_mul, mul_one, pow_mul,
    mul_inv_cancel₀ (by positivity)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Whole-space convolution; its value on an interior ball is independent of extension. -/
@[expose] noncomputable def dyadicSmooth (n : ℕ) (f : E → F) : E → F :=
  dyadicMollifier n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem dyadicSmooth_congr_ball (n : ℕ) {f g : E → F} {x : E}
    (h : EqOn f g (Metric.ball x ((2 : ℝ)⁻¹ ^ n))) :
    dyadicSmooth n f x = dyadicSmooth n g x := by
  rw [dyadicSmooth, dyadicSmooth, convolution_lsmul, convolution_lsmul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : ‖y‖ < (2 : ℝ)⁻¹ ^ n
  · rw [h (show x - y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n) by
      rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])]
  · rw [dyadicMollifier_eq_zero n (le_of_not_gt hy), zero_smul, zero_smul]

end SpontaneousStochasticity.Endpoint
