module

public import SpontaneousStochasticity.Deductions.Shells.Tail
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar

/-! # Gaussian shells with the prescribed disorder constant -/

public section

namespace SpontaneousStochasticity.Deductions.Shells

open SpontaneousStochasticity.Gaussian Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3 Homogenization MeasureTheory ShellField

/-- Lemma A.1. For all sufficiently small positive amplitudes the Gaussian
shells satisfy the standing assumptions with the white-noise disorder constant. -/
theorem shellLaw_gaussianShellLaw
    (hr : Realization) (hu : Uniqueness) (hm : Marginal)
    (h0 : ∀ {d : ℕ} {gamma : ℝ}, 2 ≤ d → 0 < gamma → gamma ≤ 1 / 4 →
      ∀ mu : ProbabilityMeasure (ShellField d), ShellLawPrefix d gamma (shellSequenceLawOf gamma mu))
    (h1 : ∀ {d : ℕ} {psi : Vec d → ℝ}, IsShellProfile d psi → ∀ a gamma : ℝ,
      ShellLawJ1 d (gaussianShellLaw d gamma a psi))
    (h3 : ∀ {d : ℕ} {psi : Vec d → ℝ}, IsShellProfile d psi → ∀ a gamma : ℝ,
      ShellLawJ3 d (gaussianShellLaw d gamma a psi))
    (h4 : ∀ {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}, IsShellProfile d psi →
      ∀ hd : 2 ≤ d, a ≠ 0 → ∀ (gamma : ℝ)
        (j1 : ShellLawJ1 d (gaussianShellLaw d gamma a psi))
        (j2 : ShellLawJ2 d (gaussianShellLaw d gamma a psi)),
      ShellLawJ4 d (gaussianShellLaw d gamma a psi) hd j1 j2)
    (hc : ∀ {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}, IsShellProfile d psi → a ≠ 0 →
      ∀ (gamma : ℝ) (M : ABKModel d), M.P = gaussianShellLaw d gamma a psi →
      Disorder.cstar M = gaussianCstar d a psi)
    (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ) (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) := by
  obtain ⟨a0, ha0, htail⟩ := (shellFernique hr hu hm d hd psi hpsi).2.2
  refine ⟨a0, ha0, fun a ha hle gamma hg hg' => ?_⟩
  have j1 := h1 hpsi a gamma
  have j2 := htail a ha hle gamma
  exact ⟨h0 hd hg hg' (gaussianZeroShellLaw d a psi), j1, j2, h3 hpsi a gamma,
    h4 hpsi hd ha.ne' gamma j1 j2, hc hpsi ha.ne' gamma _ rfl⟩

end SpontaneousStochasticity.Deductions.Shells
