module

public import SpontaneousStochasticity.Invariance.KilledLaplace
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.Indicator

/-! # Bounds and continuity for the killed pairings -/

public section

namespace SpontaneousStochasticity.Invariance

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d : ℕ}

private theorem dissipation_path_transition_eq_indicator
    (L : Vec d → PathLaw d) (G : TopologicalSpace.Opens (Vec d))
    (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    pathTransition L G t f x (integrable_dissipation_path_transition L G t f x) =
      ∫ w, {u : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G u}.indicator
        (fun u => f (u t)) w ∂(L x).toMeasure := by
  let S := {u : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G u}
  have hS : MeasurableSet S :=
    ContinuousPath.measurableSet_lt_exitTime (G : Set (Vec d)) G.isOpen t
  change (∫ w in S, f (w t) ∂(L x).toMeasure) = _
  rw [← integral_indicator hS]

private theorem norm_dissipation_path_observation_le (G : TopologicalSpace.Opens (Vec d))
    (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    ‖{u : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G u}.indicator
      (fun u => f (u t)) w‖ ≤ ‖f‖ := by
  let S := {u : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime G u}
  change ‖S.indicator (fun u => f (u t)) w‖ ≤ _
  by_cases hw : w ∈ S
  · rw [indicator_of_mem hw]
    exact f.norm_coe_le_norm _
  · rw [indicator_of_notMem hw, norm_zero]
    exact norm_nonneg _

theorem measurable_dissipation_path_transition (L : Vec d → PathLaw d) (hL : Measurable L)
    (G : TopologicalSpace.Opens (Vec d)) (f : Vec d →ᵇ ℝ) :
    Measurable (fun p : ℝ≥0 × Vec d =>
      pathTransition L G p.1 f p.2 (integrable_dissipation_path_transition L G p.1 f p.2)) := by
  let K : Kernel (ℝ≥0 × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.2).toMeasure, measurable_subtype_coe.comp (hL.comp measurable_snd)⟩
  let : IsMarkovKernel K := by
    constructor
    intro p
    change IsProbabilityMeasure (L p.2).toMeasure
    infer_instance
  let S : Set ((ℝ≥0 × Vec d) × ContinuousPath (Vec d)) :=
    {p | (p.1.1 : ℝ≥0∞) < ContinuousPath.exitTime G p.2}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp (measurable_fst.comp measurable_fst))
    ((ContinuousPath.measurable_exitTime (G : Set (Vec d)) G.isOpen).comp measurable_snd)
  let F (p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d)) := f (p.2 p.1.1)
  have hF : Measurable F := f.continuous.measurable.comp
    (ContinuousEval.continuous_eval.measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have he : (fun p : ℝ≥0 × Vec d =>
      pathTransition L G p.1 f p.2 (integrable_dissipation_path_transition L G p.1 f p.2)) =
      fun p => ∫ w, S.indicator F (p, w) ∂K p := by
    funext p
    exact dissipation_path_transition_eq_indicator L G p.1 f p.2
  rw [he]
  exact ((hF.indicator hS).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).measurable

theorem norm_dissipation_path_transition_le (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    ‖pathTransition L G t f x (integrable_dissipation_path_transition L G t f x)‖ ≤ ‖f‖ := by
  rw [dissipation_path_transition_eq_indicator]
  apply (norm_integral_le_of_norm_le (integrable_const (μ := (L x).toMeasure) ‖f‖) ?_).trans
  · simp only [integral_const, probReal_univ, one_smul, le_refl]
  · exact ae_of_all _ (norm_dissipation_path_observation_le G t f)

private theorem continuous_dissipation_path_observation
    (G : TopologicalSpace.Opens (Vec d)) (f : Vec d →ᵇ ℝ)
    (hf : tsupport f ⊆ G) (w : ContinuousPath (Vec d)) (hw : w 0 ∈ G) :
    Continuous (fun t : ℝ≥0 =>
      if (t : ℝ≥0∞) < ContinuousPath.exitTime G w then f (w t) else 0) := by
  by_cases htop : ContinuousPath.exitTime G w = ⊤
  · have hc : Continuous (fun t => f (w t)) := f.continuous.comp w.continuous
    simpa only [htop, ENNReal.coe_lt_top, ite_true] using hc
  let tau := (ContinuousPath.exitTime G w).toNNReal
  have htau : (tau : ℝ≥0∞) = ContinuousPath.exitTime G w := ENNReal.coe_toNNReal htop
  have hfront := ContinuousPath.coordinate_exitTime_mem_frontier G G.isOpen w hw htop
  have hnot : w tau ∉ G := by
    have := hfront.2
    rwa [G.isOpen.interior_eq] at this
  have hzero : f (w tau) = 0 := by
    by_contra h
    exact hnot (hf (subset_closure (show w tau ∈ Function.support f from h)))
  have hpos : 0 < tau := lt_of_le_of_ne zero_le (fun h => hnot (h ▸ hw))
  have hfun : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < ContinuousPath.exitTime G w
      then f (w t) else 0) = (Iio tau).indicator (fun t => f (w t)) := by
    funext t
    have he : ((t : ℝ≥0∞) < ContinuousPath.exitTime G w) ↔ t < tau := by
      rw [← htau, ENNReal.coe_lt_coe]
    simp only [he, indicator, mem_Iio]
  rw [hfun]
  apply continuous_indicator _ (f.continuous.comp w.continuous).continuousOn
  intro t ht
  rw [frontier_Iio' (a := tau) ⟨(0 : ℝ≥0), hpos⟩, mem_singleton_iff] at ht
  subst t
  exact hzero

/-- The expected compactly supported observation is continuous in the time,
including at an exit because its value there vanishes. -/
theorem continuous_dissipation_path_transition
    (L : Vec d → PathLaw d) (G : TopologicalSpace.Opens (Vec d))
    (f : Vec d →ᵇ ℝ) (hf : tsupport f ⊆ G) (x : Vec d)
    (hx : ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 ∈ G) :
    Continuous (fun t =>
      pathTransition L G t f x (integrable_dissipation_path_transition L G t f x)) := by
  simp_rw [dissipation_path_transition_eq_indicator]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro t
    exact ((f.continuous.measurable.comp (ContinuousPath.continuous_eval t).measurable).indicator
      (ContinuousPath.measurableSet_lt_exitTime (G : Set (Vec d)) G.isOpen t)).aestronglyMeasurable
  · exact fun t => ae_of_all _ (norm_dissipation_path_observation_le G t f)
  · exact integrable_const _
  · filter_upwards [hx] with w hw
    simpa only [indicator, mem_ofPred_eq] using continuous_dissipation_path_observation G f hf w hw

end SpontaneousStochasticity.Invariance
