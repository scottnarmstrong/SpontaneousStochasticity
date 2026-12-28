module

public import SpontaneousStochasticity.Interfaces.Event
public import MarkovProcess.Trajectory.StoppingLtTop

/-! # The future path law and polarity of points -/

public section

namespace SpontaneousStochasticity.Interfaces.Pathmod

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Event Gridselect Tight
open scoped ENNReal NNReal

/-- Given the past, the future path has the law started at the present position. -/
@[expose] def limitMarkovFutureLawStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (Asel : Set (ShellSequence d)) (hA : Asel ⊆ OmegaReg d gamma)
    (L : Asel → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
    (∀ j : Asel, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
    ∀ (j : Asel) (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d))),
      MeasurableSet[ContinuousPath.canonicalFiltration t] B →
      let past := (L j x).toMeasure.restrict B
      past.map (ContinuousPath.shift t) = past.bind (fun w => (L j (w t)).toMeasure)

end SpontaneousStochasticity.Interfaces.Pathmod
