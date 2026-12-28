module

public import SpontaneousStochasticity.Stopped.Observation
public import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Stopped.SmoothTests

/-! # The finite measure of a killed endpoint -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

noncomputable section

variable {d : ℕ}

private def endpoint (Q : Opens (Vec d)) (t : ℝ≥0)
    (μ : Measure (ContinuousPath (Vec d))) : Measure (Vec d) :=
  (μ.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w}).map (ContinuousPath.coordinateProcess t)

private theorem endpoint_restrict (Q : Opens (Vec d)) (t : ℝ≥0)
    (μ : Measure (ContinuousPath (Vec d))) :
    (endpoint Q t μ).restrict Q = endpoint Q t μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  unfold endpoint
  apply (ae_map_iff (ContinuousPath.measurable_coordinateProcess t).aemeasurable Q.isOpen.measurableSet).mpr
  have hS : MeasurableSet {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w} :=
    measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime (Q : Set (Vec d)) Q.isOpen)
  exact (ae_restrict_mem hS).mono fun w hw => ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) w t hw

private theorem integral_endpoint (Q : Opens (Vec d)) (t : ℝ≥0)
    (μ : Measure (ContinuousPath (Vec d))) (f : Vec d → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂endpoint Q t μ) = ∫ w, stoppedObservation Q f t w ∂μ := by
  have hS : MeasurableSet {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w} :=
    measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime (Q : Set (Vec d)) Q.isOpen)
  rw [endpoint, integral_map (ContinuousPath.measurable_coordinateProcess t).aemeasurable
    hf.aestronglyMeasurable, ← integral_indicator hS]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    classical
    by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
    · rw [indicator_of_mem (show w ∈ {w | (t : ℝ≥0∞) < ContinuousPath.exitTime Q w} from hw),
        stoppedObservation, ite_eq_left hw]
      rfl
    · rw [indicator_of_notMem (show w ∉ {w | (t : ℝ≥0∞) < ContinuousPath.exitTime Q w} from hw),
        stoppedObservation, ite_eq_right hw]

/-- Equality of smooth killed observations identifies the endpoint measure, including
its total mass. It therefore identifies the expectations of every bounded Borel test. -/
theorem stopped_observation_eq_of_smooth {Q : Opens (Vec d)} (t : ℝ≥0)
    (μ ν : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : 𝓓(Q, ℝ), (∫ w, stoppedObservation Q f t w ∂μ) =
      ∫ w, stoppedObservation Q f t w ∂ν)
    (g : Vec d → ℝ) (hg : Measurable g) :
    (∫ w, stoppedObservation Q g t w ∂μ) = ∫ w, stoppedObservation Q g t w ∂ν := by
  let e (ρ : Measure (ContinuousPath (Vec d))) := endpoint Q t ρ
  let eQ (ρ : Measure (ContinuousPath (Vec d))) := (e ρ).comap ((↑) : Q → Vec d)
  let emb := MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have hmap (ρ : Measure (ContinuousPath (Vec d))) :
      (eQ ρ).map ((↑) : Q → Vec d) = e ρ :=
    (map_comap_subtype_coe Q.isOpen.measurableSet _).trans (endpoint_restrict Q t ρ)
  have hfin (ρ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure ρ] :
      IsFiniteMeasure (eQ ρ) := by
    refine ⟨?_⟩
    change (e ρ).comap ((↑) : Q → Vec d) univ < ⊤
    let : IsFiniteMeasure (e ρ) := Measure.isFiniteMeasure_map _ _
    calc
      _ = e ρ (Subtype.val '' (univ : Set Q)) := emb.comap_apply (e ρ) univ
      _ < ⊤ := measure_lt_top _ _
  let := hfin μ
  let := hfin ν
  have hQeq : eQ μ = eQ ν := by
    apply stopped_measure_eq_of_smooth_tests Q
    intro f
    calc
      _ = ∫ y, f y ∂e μ := (emb.integral_map _).symm.trans
        (congrArg (fun m : Measure (Vec d) => ∫ y, f y ∂m) (hmap μ))
      _ = ∫ w, stoppedObservation Q f t w ∂μ := integral_endpoint Q t μ f f.continuous.measurable
      _ = ∫ w, stoppedObservation Q f t w ∂ν := h f
      _ = ∫ y, f y ∂e ν := (integral_endpoint Q t ν f f.continuous.measurable).symm
      _ = _ := (congrArg (fun m : Measure (Vec d) => ∫ y, f y ∂m) (hmap ν).symm).trans
        (emb.integral_map _)
  have heq : e μ = e ν := (hmap μ).symm.trans
    ((congrArg (Measure.map ((↑) : Q → Vec d)) hQeq).trans (hmap ν))
  rw [← integral_endpoint Q t μ g hg, ← integral_endpoint Q t ν g hg]
  exact congrArg (fun ρ : Measure (Vec d) => ∫ y, g y ∂ρ) heq

end

end SpontaneousStochasticity.Stopped
