module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Markov.PathRestart
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Testing the raw filtration on continuity sets -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open ContinuousPath

private theorem past_basis (ν : Measure Path) [IsFiniteMeasure ν] :
    IsTopologicalBasis {B : Set Path | IsOpen B ∧ ν (frontier B) = 0} := by
  let : MetricSpace Path := metrizableSpaceMetric _
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1) ?_
  intro w U hw hU
  obtain ⟨ε, hε, hu⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening ν {w} hε
  rw [Metric.thickening_singleton] at hnull
  exact ⟨Metric.ball w r, ⟨Metric.isOpen_ball, hnull⟩, Metric.mem_ball_self hr.1,
    (Metric.ball_subset_ball hr.2.le).trans hu⟩

/-- Equality of integrals on past events with null boundary determines all
past integrals. The basis uses the distribution of the path stopped at s. -/
theorem past_integral_eq {s : ℝ≥0} {μ : PathLaw d} {F G : Path → ℝ}
    (hF : Integrable F μ.toMeasure) (hG : Integrable G μ.toMeasure)
    (htest : ∀ A : Set Path, MeasurableSet[canonicalFiltration s] A →
      μ.toMeasure (frontier A) = 0 → (∫ w in A, F w ∂μ.toMeasure) = ∫ w in A, G w ∂μ.toMeasure)
    (A : Set Path) (hA : MeasurableSet[canonicalFiltration s] A) :
    (∫ w in A, F w ∂μ.toMeasure) = ∫ w in A, G w ∂μ.toMeasure := by
  let p := stoppedPath (alpha := Vec d) s
  have hp : Continuous p := continuous_stoppedPath_operator s
  let ν := μ.toMeasure.map p
  let B := {U : Set Path | IsOpen U ∧ ν (frontier U) = 0}
  have hb : (inferInstance : MeasurableSpace Path) = MeasurableSpace.generateFrom B :=
    BorelSpace.measurable_eq.trans (past_basis ν).borel_eq_generateFrom
  have hgen : canonicalFiltration (alpha := Vec d) s =
      MeasurableSpace.generateFrom (preimage p '' B) := by
    calc
      _ = MeasurableSpace.comap p inferInstance := (Markov.markov_stoppedPath_comap s).symm
      _ = MeasurableSpace.comap p (MeasurableSpace.generateFrom B) := congrArg _ hb
      _ = _ := MeasurableSpace.comap_generateFrom
  have hpi : IsPiSystem (preimage p '' B) := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ _
    exact ⟨U ∩ V, ⟨hU.1.inter hV.1, null_frontier_inter hU.2 hV.2⟩, preimage_inter⟩
  have hall : (∫ w, F w ∂μ.toMeasure) = ∫ w, G w ∂μ.toMeasure := by
    simpa only [Measure.restrict_univ] using
      htest univ MeasurableSet.univ (by rw [frontier_univ, measure_empty])
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic A h =>
    obtain ⟨U, hU, rfl⟩ := h
    refine htest _ ?_ ?_
    · rw [hgen]
      exact MeasurableSpace.measurableSet_generateFrom (mem_image_of_mem _ hU)
    apply measure_mono_null (hp.frontier_preimage_subset U)
    rw [← Measure.map_apply hp.measurable isClosed_frontier.measurableSet]
    exact hU.2
  | compl A hA ih =>
    have h := canonicalFiltration.le s _ hA
    rw [setIntegral_compl h hF, setIntegral_compl h hG, ih, hall]
  | iUnion f hd hm ih =>
    have hm' (i : ℕ) : MeasurableSet (f i) := canonicalFiltration.le s _ (hm i)
    rw [integral_iUnion hm' hd hF.integrableOn, integral_iUnion hm' hd hG.integrableOn]
    exact tsum_congr ih

end

end SpontaneousStochasticity.PathResults.StoppedLimit
