module

public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Gauge.Recentered
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Homogenization.Ambient.ScalarMatrix

/-! # The translated signed cutoff on the common regular sample space -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory
open Algsuperdiff.Section3 Cutoff
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Gauge

/-- The positive and negative signed cutoff fields in the centered frame
represent the two physical coefficients on the same regular sample. Each
has symmetric part νI. The recentered cutoffs of this sample converge to
`anchoredStream` by `recenteredCutoff_tendstoLocallyUniformly`. -/
theorem radial_cutoff_coeffs_translate {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (hgamma : 0 < gamma) (j : OmegaReg d gamma) (ν : {s : ℝ // 0 < s})
    (z : Vec d) (m k : ℤ) :
    let M := cutoffABKModel P hP ν
    let jPlus := cutoffSampleOfOmegaReg hgamma (translateOmegaReg z j)
    let jMinus := cutoffSampleOfOmegaReg hgamma (translateOmegaReg z (negateOmegaReg j))
    let κ := cutoff m (cutoffSampleOfOmegaReg hgamma j)
    let aPlus := coefficientCutoffCoeffOn M m jPlus (originCube d k)
    let aMinus := coefficientCutoffCoeffOn M m jMinus (originCube d k)
    ∀ x, aPlus.toCoeffField x = scalarMatrix ν.1 + κ (x + z) ∧
      aMinus.toCoeffField x = scalarMatrix ν.1 - κ (x + z) ∧
      symmPart (aPlus.toCoeffField x) = scalarMatrix ν.1 ∧
      symmPart (aMinus.toCoeffField x) = scalarMatrix ν.1 := by
  intro M jPlus jMinus κ aPlus aMinus x
  change (coefficientCutoff M.nu m jPlus) x = _ ∧ (coefficientCutoff M.nu m jMinus) x = _ ∧ _
  refine ⟨?_, ?_, symmPart_coefficientCutoff M.nu m jPlus x,
    symmPart_coefficientCutoff M.nu m jMinus x⟩
  · change (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hgamma (translateOmegaReg z j))) x = _
    rw [coefficientCutoff_apply, cutoff_translate_omegaReg]
  · change (coefficientCutoff ν.1 m
      (cutoffSampleOfOmegaReg hgamma (translateOmegaReg z (negateOmegaReg j)))) x = _
    rw [coefficientCutoff_apply, cutoff_translate_omegaReg, cutoff_negate_omegaReg, sub_eq_add_neg]

end SpontaneousStochasticity.Radial
