module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Reversal.Evaluation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Measurability of weakly continuous path laws -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology

/-- Weak continuity implies measurability for the probability-law sigma-algebra. -/
theorem measurable_selected_of_continuous {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Continuous L) : Measurable L := by
  have hb : @Measurable _ _ inferInstance (borel (PathLaw d)) L := hL.borel_measurable.mono
    (le_of_eq BorelSpace.measurable_eq.symm) le_rfl
  exact Measurable.subtype_mk (Reversal.measurable_reversal_toMeasure hb)

end SpontaneousStochasticity.Markov
