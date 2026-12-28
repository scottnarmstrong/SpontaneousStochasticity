module

import SpontaneousStochasticity.Proofs.Gaussian.ExistsUniqueGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Lemma A.1: the Gaussian shell exists, and its law is unique. -/
theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu :=
  by exact SpontaneousStochasticity.Proofs.existsUnique_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Gaussian
