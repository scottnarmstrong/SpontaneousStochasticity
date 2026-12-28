module

public import SpontaneousStochasticity.Riesz.HorizontalProjection
public import SpontaneousStochasticity.Riesz.ShellForcing
public import SpontaneousStochasticity.Riesz.ABKNormalization
public import Algsuperdiff.Section3.Provider.Corrector.StationaryCarrierTransport

/-! # ABK's unit-shell projection on the sequence carrier -/

public section

namespace SpontaneousStochasticity.Riesz

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Probability.Stationary Algsuperdiff.Section3.Provider.Corrector CoarseObservables

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Pulling the regular unit-shell projection back to the full sequence
carrier gives the same vector as applying the stationary multiplier there. -/
theorem rieszStationaryMultiplier_zeroShell (hP : ShellLaw d gamma cstar P)
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    let M := cutoffABKModel P hP ⟨1, zero_lt_one⟩
    let hmap : MeasurePreserving (ShellField.forgetShell ∘ fun ω : ShellSequence d => ω 0)
      P.toMeasure (ShellField.zeroShellRegLaw P).toMeasure :=
        ⟨ShellField.measurable_zeroShellRegMap, rfl⟩
    rieszStationaryMultiplier hP (shellForcingL2 hP 0 e he) =
      carrierTransport (HilbertVec d) hmap (ShellField.zeroShellProjectedForcing P
        (ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P M.J1.stationary)
        e (ShellField.memLp_originForcing_of_j2_tail P M.J2.gaussian_tail e he)) := by
  dsimp only
  let M := cutoffABKModel P hP ⟨1, zero_lt_one⟩
  let hmem := ShellField.memLp_originForcing_of_j2_tail P M.J2.gaussian_tail e he
  let hreg := ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P M.J1.stationary
  let hmap : MeasurePreserving (ShellField.forgetShell ∘ fun ω : ShellSequence d => ω 0)
      P.toMeasure (ShellField.zeroShellRegLaw P).toMeasure :=
    ⟨ShellField.measurable_zeroShellRegMap, rfl⟩
  let := shellSequence_vaddInvariant hP
  let := ShellField.zeroShellRegLaw_vaddInvariant P hreg
  have hequiv (x : Vec d) (ω : ShellSequence d) :
      (ShellField.forgetShell ∘ fun ω : ShellSequence d => ω 0) (x +ᵥ ω) =
        x +ᵥ (ShellField.forgetShell ∘ fun ω : ShellSequence d => ω 0) ω :=
    ShellField.forgetShell_translateReg x (ω 0)
  have hforce : carrierTransport (HilbertVec d) hmap (ShellField.zeroShellForcingL2 P e hmem) =
      shellForcingL2 hP 0 e he := by
    apply Lp.ext
    have hc := Lp.coeFn_compMeasurePreserving (ShellField.zeroShellForcingL2 P e hmem) hmap
    exact hc.trans ((hmap.quasiMeasurePreserving.ae_eq_comp
      (ShellField.coeFn_zeroShellForcingL2 P e hmem)).trans (ae_shellForcingL2 hP 0 e he).symm)
  rw [rieszStationaryMultiplier_eq_horizontalProjection hP, ← hforce]
  exact stationaryPotentialProjection_carrierTransport hmap hequiv _

/-- The prescribed unit-shell energy holds for the stationary multiplier on
the canonical sequence law. -/
theorem rieszStationaryMultiplier_zeroShell_norm_sq (hP : ShellLaw d gamma cstar P)
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    ‖rieszStationaryMultiplier hP (shellForcingL2 hP 0 e he)‖ ^ 2 = cstar * Real.log 3 := by
  rw [rieszStationaryMultiplier_zeroShell hP e he, norm_carrierTransport]
  exact abk_zeroShellProjectedForcing_norm_sq P hP ⟨e, he⟩

end SpontaneousStochasticity.Riesz
