module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of `SpontaneousStochasticity.Gaussian.existsUnique_gaussianZeroShellLaw`. -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Gaussian

theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu :=
  SpontaneousStochasticity.Deductions.Results.existsUnique_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Proofs
