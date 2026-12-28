module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The whole future on a deterministic past event -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The stopping-time restart identity at a finite deterministic time. -/
theorem pathModulus_restart_at {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) :
    let past := (L x).toMeasure.restrict B
    past.map (ContinuousPath.shift t) = past.bind (fun w => (L (w t)).toMeasure) :=
  Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t B hB

/-- Evaluate a restricted restart identity on a Borel future event. -/
theorem pathModulus_measure_past_inter_shift_of_restart {d : ℕ} {L : Vec d → PathLaw d}
    (hLm : Measurable (fun y => (L y).toMeasure))
    (x : Vec d) (t : ℝ≥0) (B E : Set (ContinuousPath (Vec d)))
    (hRestart : let past := (L x).toMeasure.restrict B
      past.map (ContinuousPath.shift t) = past.bind (fun w => (L (w t)).toMeasure))
    (hE : MeasurableSet E) :
    (L x).toMeasure (B ∩ ContinuousPath.shift t ⁻¹' E) =
      ∫⁻ w, (L (w t)).toMeasure E ∂((L x).toMeasure.restrict B) := by
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  have hcomp : Measurable (fun w : ContinuousPath (Vec d) => (L (w t)).toMeasure) :=
    hLm.comp (ContinuousPath.continuous_eval t).measurable
  have heq := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ E) hRestart
  change (((L x).toMeasure.restrict B).map (ContinuousPath.shift t)) E =
    ((L x).toMeasure.restrict B).bind (fun w => (L (w t)).toMeasure) E at heq
  rw [Measure.map_apply hshift hE, Measure.restrict_apply (hshift hE), inter_comm,
    Measure.bind_apply hE hcomp.aemeasurable] at heq
  exact heq

/-- Condition a shifted Borel event on a deterministic past event. -/
theorem pathModulus_measure_past_inter_shift {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (t : ℝ≥0) (B E : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) (hE : MeasurableSet E) :
    (L x).toMeasure (B ∩ ContinuousPath.shift t ⁻¹' E) =
      ∫⁻ w, (L (w t)).toMeasure E ∂((L x).toMeasure.restrict B) :=
  pathModulus_measure_past_inter_shift_of_restart (measurable_subtype_coe.comp hM.1)
    x t B E (pathModulus_restart_at hM x t B hB) hE

end SpontaneousStochasticity.PathModulus
