module

public import SpontaneousStochasticity.Deductions.Interior.Stopping
import SpontaneousStochasticity.Stopped.Terminal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing the time horizon from a discounted exit -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown Filter Homogenization MarkovProcess MeasureTheory Set Stopped TopologicalSpace
open scoped ENNReal NNReal Topology

variable {d : ℕ} {a : ℝ} {u f : Vec d → ℝ}

private theorem payoff_error_bound {Q : Opens (Vec d)} (ha : 0 < a)
    (hu : Continuous u) (hf : Continuous f) (hu0 : ∀ x ∉ (Q : Set (Vec d)), u x = 0)
    {A B : ℝ} (hA : ∀ x, ‖u x‖ ≤ A) (hB : ∀ x, ‖f x‖ ≤ B)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    ‖payoff a u f (ContinuousPath.exitTimeTrunc Q t w) w -
        Viscous.occupationIntegral Q a f w‖ ≤ Real.exp (-a * (t : ℝ)) * (A + B * a⁻¹) := by
  let U : C(Vec d, ℝ) := ⟨u, hu⟩
  let F : C(Vec d, ℝ) := ⟨f, hf⟩
  change ‖stoppedPotentialProcess Q a U F t w - Viscous.occupationIntegral Q a f w‖ ≤ _
  rw [stoppedPotentialProcess_eq_past hu0,
    stopped_occupation_split Q.isOpen ha hf.measurable ((norm_nonneg _).trans (hB 0)) hB t w]
  let e := Real.exp (-a * (t : ℝ))
  let p := stoppedPastOccupation Q a f t w
  let v := stoppedObservation Q u t w
  let Y := if (t : ℝ≥0∞) < ContinuousPath.exitTime Q w then
    Viscous.occupationIntegral Q a f (ContinuousPath.shift t w) else 0
  change ‖e * v + p - (p + e * Y)‖ ≤ e * _
  rw [show e * v + p - (p + e * Y) = e * (v - Y) by ring, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_stoppedObservation_le ((norm_nonneg _).trans (hA 0)) hA t w) ?_)) (Real.exp_pos _).le
  unfold Y
  split
  · exact norm_occupationIntegral_stopped_le ha ((norm_nonneg _).trans (hB 0)) hB _
  · rw [norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hB 0)) (inv_nonneg.mpr ha.le)

/-- The bounded-horizon expected payoff converges to the full occupation
integral at positive discount, including paths of infinite lifetime. -/
theorem payoff_tendsto_occupation {Q : Set (Vec d)} (hQ : IsOpen Q)
    (ha : 0 < a) (hu : Continuous u) (hf : Continuous f) (hu0 : ∀ x ∉ Q, u x = 0)
    {A B : ℝ} (hA : ∀ x, ‖u x‖ ≤ A) (hB : ∀ x, ‖f x‖ ≤ B)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ≥0 => ∫ w, payoff a u f (ContinuousPath.exitTimeTrunc Q t w) w ∂μ)
      atTop (𝓝 (∫ w, Viscous.occupationIntegral Q a f w ∂μ)) := by
  let J (t : ℝ≥0) (w : ContinuousPath (Vec d)) := payoff a u f (ContinuousPath.exitTimeTrunc Q t w) w
  let Y := Viscous.occupationIntegral Q a f
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ A + B * a⁻¹ :=
    add_nonneg ((norm_nonneg _).trans (hA 0)) (mul_nonneg hB0 (inv_nonneg.mpr ha.le))
  have hErr (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
      ‖J t w - Y w‖ ≤ Real.exp (-a * (t : ℝ)) * (A + B * a⁻¹) :=
    payoff_error_bound (Q := ⟨Q, hQ⟩) ha hu hf hu0 hA hB t w
  have hY (w : ContinuousPath (Vec d)) : ‖Y w‖ ≤ B * a⁻¹ :=
    norm_occupationIntegral_stopped_le ha hB0 hB w
  have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (-a * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).mpr
        (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A + B * a⁻¹ + B * a⁻¹)
  · exact Eventually.of_forall fun t =>
      (payoff_at_stop_measurable (a := a) hu.measurable hf.measurable hQ t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun w =>
      calc
        ‖J t w‖ = ‖(J t w - Y w) + Y w‖ := by rw [sub_add_cancel]
        _ ≤ ‖J t w - Y w‖ + ‖Y w‖ := norm_add_le _ _
        _ ≤ A + B * a⁻¹ + B * a⁻¹ := by
          refine add_le_add ((hErr t w).trans ?_) (hY w)
          have hdiscount : Real.exp (-a * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) t.coe_nonneg)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiscount hC0
  · exact integrable_const _
  · exact Eventually.of_forall fun w => tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun t => hErr t w)
        (by simpa only [zero_mul] using hexp.mul_const (A + B * a⁻¹)))

end SpontaneousStochasticity.Deductions.Interior
