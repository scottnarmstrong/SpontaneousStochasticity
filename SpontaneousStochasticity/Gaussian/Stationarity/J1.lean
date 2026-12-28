module

public import Algsuperdiff.Frozen.Assumptions.ShellLawJ1
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
import SpontaneousStochasticity.Gaussian.Sequence.Law
import SpontaneousStochasticity.Gaussian.Stationarity.PointValues
import SpontaneousStochasticity.Gaussian.Stationarity.Range

/-! # The Gaussian shell sequence satisfies (J1) -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {psi : Vec d → ℝ}

/-- The Gaussian shell sequence satisfies all four clauses of (J1). -/
theorem shellLawJ1_gaussianShellLaw (hpsi : IsShellProfile d psi) (a gamma : ℝ) :
    ShellLawJ1 d (gaussianShellLaw d gamma a psi) := by
  let P := gaussianShellLaw d gamma a psi
  let mu := gaussianZeroShellLaw d a psi
  have hzero : ShellField.zeroShellLaw P = mu :=
    zeroShellLaw_shellSequenceLawOf gamma mu
  have hm : Measure.map (fun F : ℤ → ShellField d => F 0) P.toMeasure = mu.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hzero
  have hIntegrable (x : Vec d) : Integrable (fun j : ShellField d => j x)
      (Measure.map (fun F : ℤ → ShellField d => F 0) P.toMeasure) := by
    rw [hm]
    exact integrable_gaussianZeroShellLaw_eval hpsi a x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hIntegrable x).comp_measurable ShellField.measurable_zeroShellMap
  · intro x
    calc
      _ = ∫ j : ShellField d, j x
          ∂Measure.map (fun F : ℤ → ShellField d => F 0) P.toMeasure :=
        (integral_map ShellField.measurable_zeroShellMap.aemeasurable
          (hIntegrable x).aestronglyMeasurable).symm
      _ = 0 := by
        rw [hm]
        exact integral_gaussianZeroShellLaw_eval hpsi a x
  · intro z
    change Measure.map (ShellField.translate z) (ShellField.zeroShellLaw P).toMeasure = _
    rw [hzero]
    exact congrArg ProbabilityMeasure.toMeasure (map_translate_gaussianZeroShellLaw hpsi a z)
  · intro U V hU hV hsep
    change ProbabilityTheory.Indep (ShellField.lihLocalSigma U) (ShellField.lihLocalSigma V)
      (ShellField.zeroShellLaw P).toMeasure
    rw [hzero]
    exact indep_lihLocalSigma_gaussianZeroShellLaw hpsi a U V hU hV hsep

end SpontaneousStochasticity.Gaussian
