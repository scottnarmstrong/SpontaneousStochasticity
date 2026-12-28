module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Trajectory.StoppingLtTop

/-! # The conservative strong Markov property on canonical path space -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory

/-- A conservative time-homogeneous path family, started at its parameter and
satisfying the restart identity on the finite part of each stopping time. -/
@[expose] def IsStrongMarkovPathFamily {d : ℕ}
    (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)) : Prop :=
  Measurable L ∧ K.IsConservative ∧
  (∀ x : Vec d, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧
  (∀ (t : NNReal) (x : Vec d), (L x).toMeasure.map (ContinuousPath.eval t) = K t x) ∧
  ∀ (x : Vec d) (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (htau : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) tau)
    (A : Set (ContinuousPath (Vec d))), MeasurableSet[htau.measurableSpace] A →
      let mu := (L x).toMeasure.restrict (A ∩ {w | tau w < ⊤})
      mu.map (fun w => ContinuousPath.shift ((tau w).untopD 0) w) =
        mu.bind (fun w => (L (w ((tau w).untopD 0))).toMeasure)

end SpontaneousStochasticity
