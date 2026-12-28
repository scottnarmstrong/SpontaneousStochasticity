module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

open scoped Classical in
/-- The law of the zero shell: the unique law with the Gaussian characterization (it exists and is
unique for every admissible profile, `existsUnique_gaussianZeroShellLaw`). The `else` value is never
used; consumers use `isGaussianZeroShellLaw_gaussianZeroShellLaw` only. -/
@[expose] noncomputable def gaussianZeroShellLaw (d : ℕ) (a : ℝ) (psi : Vec d → ℝ) :
    ProbabilityMeasure (ShellField d) :=
  if h : ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu then
    h.choose
  else
    diracProba (Subtype.mk ((0 : C(Vec d, Mat d)), (0 : C(Vec d, Vec d →L[ℝ] Mat d)),
        (0 : C(Vec d, Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))))
        ⟨fun x => hasFDerivAt_const (0 : Mat d) x,
          fun x => hasFDerivAt_const (0 : Vec d →L[ℝ] Mat d) x,
          fun _ _ _ => by simp⟩ : ShellField d)

end SpontaneousStochasticity.Gaussian
