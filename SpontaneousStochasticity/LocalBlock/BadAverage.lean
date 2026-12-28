module

public import SpontaneousStochasticity.Shell.WindowIndependence
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CoarseObservables.LocalCutoff

/-! # The bad-cell average in a separated family of translates -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions

/-- Translating the sample pulls a local observable back to the
corresponding translated window. -/
theorem localBlock_translate_lowerSigma {d : ℕ} (m : ℤ) (W : Set (Vec d)) (z : Vec d) :
    @Measurable _ _ (Shell.lowerSigma m ((fun x => x + z) '' W)) (Shell.lowerSigma m W)
      (ShellField.translateSequence z) := by
  let V := (fun x => x + z) '' W
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m V
  change @Measurable _ _ (Shell.lowerSigma m V)
    (MeasurableSpace.comap (fun (ω : ShellSequence d) (p : Set.Iic m × W) => ω p.1 p.2)
      MeasurableSpace.pi) (ShellField.translateSequence z)
  rw [measurable_comap_iff]
  apply Measurable.of_eval
  intro p
  let e (ω : ShellSequence d) (q : Set.Iic m × V) := ω q.1 q.2
  let q : Set.Iic m × V := (p.1, ⟨p.2.1 + z, ⟨p.2.1, p.2.2, rfl⟩⟩)
  have he : Measurable e := comap_measurable e
  have hh := (measurable_pi_apply (X := fun _ => Mat d) q).comp he
  exact hh

end SpontaneousStochasticity.LocalBlock
