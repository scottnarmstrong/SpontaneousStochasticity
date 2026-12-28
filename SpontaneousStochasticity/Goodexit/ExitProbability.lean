module

public import SpontaneousStochasticity.Goodexit.Restart
public import SpontaneousStochasticity.Goodexit.ScaleChoice
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Exponential Markov inequality for cube exits

The negative-exponential exit transform bounds the finite-time exit
probability. The scale inequalities in Step 4 turn the resulting estimate
into the decay in the paper's displacement profile.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Process.ContinuousPath Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem exit_measure_le_exp_mul_laplace (μ : Measure (ContinuousPath (Vec d)))
    (U : Set (Vec d)) (hU : IsOpen U) (t : NNReal) (lam : ℝ) (hlam : 0 ≤ lam) :
    μ {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (lam * (t : ℝ))) *
        ∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime U) w ∂μ := by
  let τ := ContinuousPath.exitTime U
  let f := discountedStoppingWeight lam τ
  let a := ENNReal.ofReal (Real.exp (-(lam * (t : ℝ))))
  have hf : Measurable f := measurable_discountedStoppingWeight τ
    (ContinuousPath.isStoppingTime_exitTime U hU) lam
  have hsub : {w | τ w ≤ (t : ℝ≥0∞)} ⊆ {w | a ≤ f w} := by
    intro w hw
    have hfin : τ w < ⊤ := lt_of_le_of_lt hw ENNReal.coe_lt_top
    change a ≤ f w
    rw [show f w = ENNReal.ofReal (Real.exp (-lam * (τ w).toReal)) from
      indicator_of_mem (s := {w | τ w < ⊤}) hfin _]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top hw) hlam)
  have hbound := (mul_le_mul_right (measure_mono (μ := μ) hsub) a).trans
    (mul_meas_ge_le_lintegral hf a)
  have hinv : ENNReal.ofReal (Real.exp (lam * (t : ℝ))) * a = 1 := by
    dsimp only [a]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have h := mul_le_mul_right hbound (ENNReal.ofReal (Real.exp (lam * (t : ℝ))))
  change μ {w | τ w ≤ (t : ℝ≥0∞)} ≤ ENNReal.ofReal (Real.exp (lam * (t : ℝ))) * ∫⁻ w, f w ∂μ
  rwa [← mul_assoc, hinv, one_mul] at h

/-- Step 4's final deduction from the chained transform estimate and its
scale budget, on an arbitrary continuous path law. -/
theorem exit_probability_le_of_laplace (μ : Measure (ContinuousPath (Vec d)))
    (U : Set (Vec d)) (hU : IsOpen U) (t : NNReal) {T ce K delta b : ℝ}
    (hT : 0 < T) (hce : 0 < ce)
    (htime : (t : ℝ) / T ≤ ce / 2 * K) (hscale : delta ^ 2 * b ≤ K)
    (hLaplace : (∫⁻ w, discountedStoppingWeight T⁻¹ (ContinuousPath.exitTime U) w ∂μ) ≤
      ENNReal.ofReal (Real.exp (-(ce * K)))) :
    μ {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (- (ce * delta ^ 2 / 2) * b)) := by
  refine (exit_measure_le_exp_mul_laplace μ U hU t T⁻¹ (inv_nonneg.2 hT.le)).trans
    ((mul_le_mul_right hLaplace _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ ce / 2)
  rw [inv_mul_eq_div]
  linarith only [htime, h]

end SpontaneousStochasticity.Goodexit
