module

public import SpontaneousStochasticity.Statements.Defs.StoppedPotentialProcess
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import MarkovProcess.Path.ExitTimeShift
import MarkovProcess.Trajectory.ExpectedExitTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Discounted occupation and the killed coordinate observations -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- The value of a test at a fixed time, with the path killed at its first exit. -/
@[expose] def stoppedObservation (Q : Set (Vec d)) (f : Vec d → ℝ)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ℝ :=
  if (t : ℝ≥0∞) < ContinuousPath.exitTime Q w then f (w t) else 0

theorem measurable_stoppedObservation_joint {Q : Set (Vec d)} (hQ : IsOpen Q)
    {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (fun p : ContinuousPath (Vec d) × ℝ≥0 => stoppedObservation Q f p.2 p.1) := by
  exact Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
      ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst))
    (hf.comp ContinuousEval.continuous_eval.measurable) measurable_const

theorem norm_stoppedObservation_le {Q : Set (Vec d)} {f : Vec d → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ x, ‖f x‖ ≤ b) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    ‖stoppedObservation Q f t w‖ ≤ b := by
  unfold stoppedObservation
  split
  · exact hf _
  · simpa only [norm_zero] using hb

private theorem stopped_at_first_exit {Q : Set (Vec d)} (hQ : IsOpen Q)
    (w : ContinuousPath (Vec d)) (h : ContinuousPath.exitTime Q w ≠ ⊤) :
    w (ContinuousPath.exitTime Q w).toNNReal ∉ Q := by
  by_cases h0 : w 0 ∈ Q
  · exact (hQ.frontier_eq ▸ ContinuousPath.coordinate_exitTime_mem_frontier Q hQ w h0 h).2
  · have he : ContinuousPath.exitTime Q w = 0 := by
      exact le_antisymm (ContinuousPath.exitTime_le_of_notMem Q w 0 h0) bot_le
    simpa only [he, ENNReal.toNNReal_zero] using h0

theorem continuous_stoppedObservation_time {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : C(Vec d, ℝ)) (hf : ∀ x ∉ Q, f x = 0) (w : ContinuousPath (Vec d)) :
    Continuous (fun t => stoppedObservation Q f t w) := by
  let τ := ContinuousPath.exitTime Q w
  have hc : Continuous (fun t : ℝ≥0 => f (w t)) := f.continuous.comp w.continuous
  by_cases h : τ = ⊤
  · simpa only [stoppedObservation, show ContinuousPath.exitTime Q w = ⊤ from h,
      ENNReal.coe_lt_top, ite_true] using hc
  · have heq : (fun t => stoppedObservation Q f t w) =
        (Iio τ.toNNReal).indicator (fun t => f (w t)) := by
      funext t
      simp only [stoppedObservation, indicator_apply, mem_Iio, ← ENNReal.coe_lt_coe,
        ENNReal.coe_toNNReal h, τ]
    rw [heq]
    apply continuous_indicator _ hc.continuousOn
    intro t ht
    have hτ : t = τ.toNNReal := by
      apply le_antisymm
      · exact (closure_minimal (s := Iio τ.toNNReal) Iio_subset_Iic_self isClosed_Iic) ht.1
      · have hn : t ∉ interior (Iio τ.toNNReal) := ht.2
        rw [isOpen_Iio.interior_eq] at hn
        exact le_of_not_gt hn
    exact hτ ▸ hf _ (stopped_at_first_exit hQ w h)

theorem stoppedPotentialProcess_eq_observation {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} {u f : C(Vec d, ℝ)} (hu : ∀ x ∉ (Q : Set (Vec d)), u x = 0)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    stoppedPotentialProcess Q lam u f t w =
      Real.exp (-lam * (t : ℝ)) * stoppedObservation Q u t w +
        ∫ r in (0 : ℝ)..(ContinuousPath.exitTimeTrunc Q t w : ℝ),
          Real.exp (-lam * r) * f (w r.toNNReal) := by
  let τ := ContinuousPath.exitTime (Q : Set (Vec d)) w
  have htau : (↑(ContinuousPath.exitTimeTrunc Q t w) : ℝ≥0∞) = min τ (t : ℝ≥0∞) :=
    ContinuousPath.coe_exitTimeTrunc_ennreal _ _ _
  unfold stoppedPotentialProcess stoppedObservation
  dsimp only
  by_cases h : (t : ℝ≥0∞) < τ
  · have he : ContinuousPath.exitTimeTrunc Q t w = t := by
      exact ENNReal.coe_injective (htau.trans (min_eq_right h.le))
    rw [he, ite_eq_left h]
  · have hfin : τ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (le_of_not_gt h) ENNReal.coe_lt_top)
    have he : ContinuousPath.exitTimeTrunc Q t w = τ.toNNReal :=
      ENNReal.coe_injective ((htau.trans (min_eq_left (le_of_not_gt h))).trans
        (ENNReal.coe_toNNReal hfin).symm)
    have hz : u (w (ContinuousPath.exitTimeTrunc Q t w)) = 0 := by
      rw [he]
      exact hu _ (stopped_at_first_exit Q.isOpen w hfin)
    rw [hz, ite_eq_right h, mul_zero, mul_zero]

/-- The exponentially discounted killed time observation is integrable even for infinite exit time. -/
theorem integrable_stopped_discount {Q : Set (Vec d)} (hQ : IsOpen Q)
    {lam : ℝ} (hlam : 0 < lam) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 0 ≤ b) (hb' : ∀ x, ‖f x‖ ≤ b) (w : ContinuousPath (Vec d)) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w)
      (Ici 0) := by
  have hE := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0)
  refine (hE.const_mul b).mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
  · exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      ((measurable_stoppedObservation_joint hQ hf).comp
        (measurable_const.prodMk measurable_real_toNNReal)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm b]
    exact mul_le_mul_of_nonneg_left (norm_stoppedObservation_le hb hb' _ _) (Real.exp_pos _).le

theorem occupationIntegral_eq_stoppedObservation {Q : Set (Vec d)}
    (lam : ℝ) (f : Vec d → ℝ) (w : ContinuousPath (Vec d)) :
    Viscous.occupationIntegral Q lam f w =
      ∫ r in Ici (0 : ℝ), Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w := by
  let A := {r : ℝ | (↑r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const
  have hEq : (fun r : ℝ => Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w) =
      A.indicator (fun r : ℝ => Real.exp (-lam * r) * f (w r.toNNReal)) := by
    funext r
    by_cases hr : r ∈ A
    · rw [indicator_of_mem hr]
      exact congrArg (Real.exp (-lam * r) * ·) (ite_eq_left hr)
    · rw [indicator_of_notMem hr]
      change Real.exp (-lam * r) * (if r ∈ A then _ else _) = _
      rw [ite_eq_right hr, mul_zero]
  rw [hEq, integral_indicator hA, Measure.restrict_restrict hA, inter_comm]
  rfl

end

end SpontaneousStochasticity.Stopped
