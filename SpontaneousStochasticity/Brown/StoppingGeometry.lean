module

public import SpontaneousStochasticity.Brown.Heat
public import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Geometry and measurability of a bounded stop

Up to a truncated exit, paths that start inside the domain remain in its
closure. Occupation over the stopped interval is measurable by writing the
interval as a jointly measurable restriction in time and path.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The Brownian path starts at its prescribed point almost surely. -/
theorem brownianPathLaw_ae_start (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) :
    ∀ᵐ p ∂(brownianPathLaw sigma x).toMeasure, p 0 = x := by
  let eval : ContinuousPath (Vec d) → Vec d := fun p => p 0
  have he : Measurable eval := (ContinuousPath.continuous_eval 0).measurable
  have hmap : (brownianPathLaw sigma x).toMeasure.map eval = Measure.dirac x := by
    change (brownianPathLaw sigma x).toMeasure.map (fun p => p 0) = _
    rw [brownianPathLaw_map_eval_pi, ← brownianHeatSemigroup_apply,
      SubMarkovKernelSemigroup.zero, Kernel.id_apply]
  have h : ∀ᵐ y ∂(brownianPathLaw sigma x).toMeasure.map eval, y ∈ ({x} : Set (Vec d)) := by
    rw [hmap]
    exact ae_dirac_iff (measurableSet_singleton x) |>.mpr rfl
  exact (ae_map_iff he.aemeasurable (measurableSet_singleton x)).1 h

theorem brownian_exp_discount_norm_le_one {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    ‖Real.exp (-lam * s)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hs

theorem brownian_bounded_stopped_interval {lam : ℝ} (hlam : 0 ≤ lam)
    {g : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ z, ‖g z‖ ≤ M)
    (p : ContinuousPath (Vec d)) {s t : NNReal} (hst : s ≤ t) :
    ‖∫ r in (0 : ℝ)..(s : ℝ), Real.exp (-lam * r) * g (p (Real.toNNReal r))‖ ≤ (t : ℝ) * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (s : ℝ)) (C := M)
      (f := fun r => Real.exp (-lam * r) * g (p (Real.toNNReal r))) (by
        intro r hr
        rw [uIoc_of_le s.coe_nonneg] at hr
        rw [norm_mul]
        exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam hr.1.le) (hg _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [sub_zero, abs_of_nonneg s.coe_nonneg, mul_comm M] at h
  exact h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hst) hM)

variable {α : Type*} [MetricSpace α]

/-- Points visited no later than the truncated exit belong to the closed domain. -/
theorem brownian_mem_closure_of_le_exitTimeTrunc (U : Set α) (hU : IsOpen U)
    (p : ContinuousPath α) (hp : p 0 ∈ U) (t s : NNReal)
    (hs : s ≤ ContinuousPath.exitTimeTrunc U t p) : p s ∈ closure U := by
  have hle : (s : ℝ≥0∞) ≤ ContinuousPath.exitTime U p := by
    have h : (s : WithTop NNReal) ≤ (ContinuousPath.exitTimeTrunc U t p : WithTop NNReal) :=
      WithTop.coe_le_coe.mpr hs
    rw [ContinuousPath.coe_exitTimeTrunc] at h
    exact h.trans (min_le_left _ _)
  rcases hle.lt_or_eq with hlt | he
  · exact subset_closure (ContinuousPath.mem_of_lt_exitTime U p s hlt)
  · have hfin : ContinuousPath.exitTime U p ≠ ⊤ := by rw [← he]; exact ENNReal.coe_ne_top
    have hf := ContinuousPath.coordinate_exitTime_mem_frontier U hU p hp hfin
    rw [← he, ENNReal.toNNReal_coe] at hf
    exact frontier_subset_closure hf

variable [MeasurableSpace α] [BorelSpace α]

/-- A bounded stopped occupation integral is measurable for measurable data. -/
theorem brownian_measurable_stopped_interval {u : α → ℝ} (hu : Measurable u) (lam : ℝ)
    (S : ContinuousPath α → NNReal) (hS : Measurable S) :
    Measurable (fun p =>
      ∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) * u (p (Real.toNNReal s))) := by
  have hev : Measurable (fun q : ContinuousPath α × ℝ => q.1 (Real.toNNReal q.2)) :=
    ContinuousEval.continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hs : MeasurableSet
      {q : ContinuousPath α × ℝ | (0 : ℝ) < q.2 ∧ q.2 ≤ (S q.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hS.comp measurable_fst)))
  have hJoint : Measurable (fun q : ContinuousPath α × ℝ =>
      Real.exp (-lam * q.2) * u (q.1 (Real.toNNReal q.2))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul (hu.comp hev)
  have he :
      (fun p => ∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) * u (p (Real.toNNReal s))) =
        fun p : ContinuousPath α => ∫ s : ℝ,
          {q : ContinuousPath α × ℝ | (0 : ℝ) < q.2 ∧ q.2 ≤ (S q.1 : ℝ)}.indicator
            (fun q => Real.exp (-lam * q.2) * u (q.1 (Real.toNNReal q.2))) (p, s) := by
    funext p
    rw [intervalIntegral.integral_of_le (S p).coe_nonneg,
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact ((hJoint.indicator hs).stronglyMeasurable).integral_prod_right'.measurable

end SpontaneousStochasticity.Brown
