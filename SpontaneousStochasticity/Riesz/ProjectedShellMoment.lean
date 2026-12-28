module

public import SpontaneousStochasticity.Riesz.PotentialRange
public import SpontaneousStochasticity.Riesz.ShellForcing
import SpontaneousStochasticity.Riesz.ABKProjectionTransport

/-! # The prescribed second moment of every projected shell -/

public section

namespace SpontaneousStochasticity.Riesz

open Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary Riesz projection of the origin forcing from shell `k`
has the squared norm prescribed by J4 and the triadic scaling law. -/
theorem rieszStationaryMultiplier_shellForcing_norm_sq (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    ‖rieszStationaryMultiplier hP (shellForcingL2 hP k e he)‖ ^ 2 =
      (3 : ℝ) ^ (2 * gamma * (k : ℝ)) * cstar * Real.log 3 := by
  rw [rieszStationaryMultiplier_eq_shellPotentialProjection,
    shellPotentialProjection_shellForcing_norm_sq hP k e he,
    ← rieszStationaryMultiplier_eq_shellPotentialProjection hP,
    rieszStationaryMultiplier_zeroShell_norm_sq hP e he, ← mul_assoc]

/-- Shell moment in the closed-potential-space representation. -/
theorem shellPotentialProjection_shellForcing_norm_sq_eq (hP : ShellLaw d gamma cstar P)
    (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    ‖(Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        (shellForcingL2 hP k e he)‖ ^ 2 =
      (3 : ℝ) ^ (2 * gamma * (k : ℝ)) * cstar * Real.log 3 := by
  rw [← rieszStationaryMultiplier_eq_shellPotentialProjection hP]
  exact rieszStationaryMultiplier_shellForcing_norm_sq hP k e he

end SpontaneousStochasticity.Riesz
