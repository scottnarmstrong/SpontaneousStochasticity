module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition

/-! # Positive-viscosity effective diffusivity -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 MeasureTheory

/-- The effective diffusivity of the stationary cutoff at level `m`. The ABK
model uses the same shell law at every positive viscosity. -/
@[expose] noncomputable def effectiveDiffusivity {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) : {s : ℝ // 0 < s} := by
  have hPrefix : ShellLawPrefix d gamma P := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h
  have hj1 : ShellLawJ1 d P := by
    obtain ⟨_, h, _, _, _, _⟩ := hP
    exact h
  have hj2 : ShellLawJ2 d P := by
    obtain ⟨_, _, h, _, _, _⟩ := hP
    exact h
  have hj3 : ShellLawJ3 d P := by
    obtain ⟨_, _, _, h, _, _⟩ := hP
    exact h
  have hj4 : ShellLawJ4 d P hPrefix.dimension hj1 hj2 := by
    obtain ⟨_, _, _, _, h, _⟩ := hP
    exact h
  exact Annealed.sigmaBar
    { nu := nu.1
      nu_pos := nu.2
      gamma := gamma
      P := P
      shellPrefix := hPrefix
      J1 := hj1
      J2 := hj2
      J3 := hj3
      J4 := hj4 } m

end SpontaneousStochasticity
