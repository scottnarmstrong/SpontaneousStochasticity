module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Characterization

/-! # The ABK model at positive viscosity

The shell law and J4 normalization are independent of viscosity. The
annealed limit uses the unanchored cutoff coefficient.
-/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Filter Homogenization Homogenization.Book MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ}

/-- Admit the same canonical shell law to ABK at any positive viscosity. -/
@[expose] def cutoffABKModel
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) : ABKModel d where
  nu := nu.1
  nu_pos := nu.2
  gamma := gamma
  P := P
  shellPrefix := by obtain ⟨h, _, _, _, _, _⟩ := hP; exact h
  J1 := by obtain ⟨_, h, _, _, _, _⟩ := hP; exact h
  J2 := by obtain ⟨_, _, h, _, _, _⟩ := hP; exact h
  J3 := by obtain ⟨_, _, _, h, _, _⟩ := hP; exact h
  J4 := by obtain ⟨_, _, _, _, h, _⟩ := hP; exact h

theorem cutoffABKModel_cstar
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) :
    Disorder.cstar (cutoffABKModel P hP nu) = cstar := by
  obtain ⟨_, _, _, _, _, h⟩ := hP
  exact h

theorem effectiveDiffusivity_eq_sigmaBar
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) :
    effectiveDiffusivity P hP m nu = Annealed.sigmaBar (cutoffABKModel P hP nu) m :=
  rfl

/-- The annealed doubled-matrix limit characterizes the positive effective
diffusivity. Both blocks carry the same scalar, with reciprocal normalization
in the second block. -/
theorem effectiveDiffusivity_characterization
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) :
    let annealed := fun n : ℕ =>
      toFullBlockMat (Ch04.annealedBlockMatrixAtScale
        (Cutoff.coefficientCutoffLaw (cutoffABKModel P hP nu) m) (n : ℤ))
    let diagonal := fun s : ℝ =>
      toFullBlockMat (Ch02.blockDiag (s • (1 : Mat d)) (s⁻¹ • (1 : Mat d)))
    let s := (effectiveDiffusivity P hP m nu : ℝ)
    0 < s ∧ Tendsto annealed atTop (nhds (diagonal s)) ∧
      ∀ other : ℝ, 0 < other →
        Tendsto annealed atTop (nhds (diagonal other)) → other = s := by
  exact Annealed.sigmaBar_characterization (cutoffABKModel P hP nu) m

end SpontaneousStochasticity.CoarseObservables
