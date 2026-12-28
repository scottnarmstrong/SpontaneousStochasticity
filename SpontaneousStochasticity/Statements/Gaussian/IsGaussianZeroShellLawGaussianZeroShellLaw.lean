module

import SpontaneousStochasticity.Proofs.Gaussian.IsGaussianZeroShellLawGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Lemma A.1: the law of the Gaussian shell is centered and Gaussian, with the covariance of the
paper. -/
theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) :=
  by exact SpontaneousStochasticity.Proofs.isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Gaussian
