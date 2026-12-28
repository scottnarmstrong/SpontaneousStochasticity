module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- A locally uniform Lévy–Prokhorov limit on a measurable, sign-invariant
full-probability subset of the regular samples. -/
@[expose] noncomputable def IsInviscidLimitFamily {d : ℕ} {gamma : ℝ}
    (P : ProbabilityMeasure (ShellSequence d))
    (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) : Prop :=
  letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
  ∀ j : A, ∀ E : Set (Vec d), IsCompact E →
    ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
        levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure (L j x).toMeasure < eps

end SpontaneousStochasticity
