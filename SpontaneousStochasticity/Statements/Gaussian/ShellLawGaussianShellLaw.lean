module

import SpontaneousStochasticity.Proofs.Gaussian.ShellLawGaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Lemma A.1: for every admissible profile and every small amplitude, the Gaussian shells satisfy
the assumptions of the paper. -/
theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) :=
  by exact SpontaneousStochasticity.Proofs.shellLaw_gaussianShellLaw d hd psi hpsi

end SpontaneousStochasticity.Gaussian
