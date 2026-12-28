module

public import Algsuperdiff.Assumptions.ShellField.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.MeasureTheory.Constructions.Projective

/-! # Determination of shell laws by the finite laws of their scalar evaluations -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

/-- Two shell laws agreeing on the joint distributions of every finite collection of
scalar point evaluations are equal. -/
theorem shellFieldLaw_ext_of_pointValues {d : ℕ} {mu nu : ProbabilityMeasure (ShellField d)}
    (h : ∀ I : Finset (Vec d × Fin d × Fin d),
      mu.toMeasure.map (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2) =
      nu.toMeasure.map (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2)) :
    mu = nu := by
  let eval : ShellField d → (Vec d × Fin d × Fin d → ℝ) :=
    fun j p => j p.1 p.2.1 p.2.2
  have heval : Measurable eval := Measurable.of_eval fun p =>
    ShellField.measurable_eval_entry p.1 p.2.1 p.2.2
  let P (I : Finset (Vec d × Fin d × Fin d)) : Measure (I → ℝ) :=
    mu.toMeasure.map (I.restrict ∘ eval)
  let (I : Finset (Vec d × Fin d × Fin d)) : IsFiniteMeasure (P I) :=
    Measure.isFiniteMeasure_map _ _
  have hrestrict (I : Finset (Vec d × Fin d × Fin d)) :
      Measurable (I.restrict : (Vec d × Fin d × Fin d → ℝ) → I → ℝ) :=
    Measurable.of_eval fun p : I => measurable_pi_apply p.1
  have hmu : IsProjectiveLimit (mu.toMeasure.map eval) P := by
    intro I
    rw [Measure.map_map (hrestrict I) heval]
  have hnu : IsProjectiveLimit (nu.toMeasure.map eval) P := by
    intro I
    rw [Measure.map_map (hrestrict I) heval]
    exact (h I).symm
  have hmap := hmu.unique hnu
  have hcomap : MeasurableSpace.pi.comap eval = shellFieldMeasurableSpace d := by
    refine le_antisymm heval.comap_le ?_
    let m : MeasurableSpace (ShellField d) := MeasurableSpace.pi.comap eval
    change @Measurable _ _ m (shellFieldMeasurableSpace d) id
    let _ : MeasurableSpace (ShellField d) := m
    apply Shell.measurable_shellField_iff_eval.2
    intro x
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    exact (measurable_pi_apply (x, i, k)).comp (measurable_iff_comap_le.2 le_rfl : Measurable eval)
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  rw [← hcomap] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply heval ht, hmap, Measure.map_apply heval ht]

end SpontaneousStochasticity.Gaussian
