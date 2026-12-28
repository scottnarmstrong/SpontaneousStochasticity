module

public import SpontaneousStochasticity.CoarseObservables.Model

/-! # The prescribed J4 normalization

For the canonical shell law, ABK's stationary projection of the unit-shell
forcing has squared norm exactly `cstar * log 3`. The viscosity used to
package the law into an ABK model is immaterial.
-/

public section

namespace SpontaneousStochasticity.Riesz

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
  CoarseObservables

/-- The positive projection in ABK's J4 has the prescribed shell-zero energy. -/
theorem abk_zeroShellProjectedForcing_norm_sq {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (e : {e : Vec d // Book.Ch02.vecNorm e = 1}) :
    let M := cutoffABKModel P hP ⟨1, zero_lt_one⟩
    ‖ShellField.zeroShellProjectedForcing P
        (ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P M.J1.stationary)
        e.1 (ShellField.memLp_originForcing_of_j2_tail P M.J2.gaussian_tail e.1 e.2)‖ ^ 2 =
      cstar * Real.log 3 := by
  let M := cutoffABKModel P hP ⟨1, zero_lt_one⟩
  have he := (Disorder.cstar_characterization M).2.1 e
  rw [cutoffABKModel_cstar P hP ⟨1, zero_lt_one⟩] at he
  rw [ShellField.zeroShellPotentialCorrector, norm_neg] at he
  exact he

end SpontaneousStochasticity.Riesz
