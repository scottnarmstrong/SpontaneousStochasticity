module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of the standing assumptions of the Gaussian shell law. -/

public section

namespace SpontaneousStochasticity.Proofs

open Gaussian Homogenization

theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) :=
  SpontaneousStochasticity.Deductions.Results.shellLaw_gaussianShellLaw d hd psi hpsi

end SpontaneousStochasticity.Proofs
