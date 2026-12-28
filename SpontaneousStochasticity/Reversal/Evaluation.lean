module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Borel evaluation of path probabilities -/

public section

namespace SpontaneousStochasticity.Reversal

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped Topology

/-- Weak-Borel measurability of laws gives measurable evaluation on every Borel set. -/
theorem measurable_reversal_toMeasure {d : ℕ} {S : Type*} [MeasurableSpace S]
    {F : S → PathLaw d} (hF : @Measurable _ _ inferInstance (borel (PathLaw d)) F) :
    Measurable (fun z => (F z).toMeasure) := by
  let : ∀ z, IsProbabilityMeasure (F z).toMeasure := fun z => (F z).2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
  intro U hU
  have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
      (fun mu : PathLaw d => mu.toMeasure U) := by
    let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
    let : BorelSpace (PathLaw d) := ⟨rfl⟩
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro mu
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (show Tendsto id (𝓝 mu) (𝓝 mu) from tendsto_id) hU
  exact hEval.comp hF

end SpontaneousStochasticity.Reversal
