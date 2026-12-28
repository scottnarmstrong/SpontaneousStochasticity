module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of `SpontaneousStochasticity.Gaussian.isGaussianZeroShellLaw_gaussianZeroShellLaw`. -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Gaussian

theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) :=
  SpontaneousStochasticity.Deductions.Results.isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Proofs
