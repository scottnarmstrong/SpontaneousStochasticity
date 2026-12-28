module

public import SpontaneousStochasticity.Interfaces.Gridselect
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # The common sign and triadic dilation hull -/

public section

namespace SpontaneousStochasticity.SelectionGrid

open Algsuperdiff.Frozen.Assumptions Interfaces.Gridselect MeasureTheory Set

private theorem gridNegate_involutive {d : ℕ} :
    Function.Involutive (ShellField.negateSequence (d := d)) := by
  intro j
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

private theorem mem_selectionSymmetryHull {d : ℕ} {gamma : ℝ} {A : Set (ShellSequence d)}
    {j : ShellSequence d} :
    j ∈ selectionSymmetryHull gamma A ↔
      ∀ m : ℤ, Shell.dilate gamma m j ∈ A ∧ ShellField.negateSequence (Shell.dilate gamma m j) ∈ A := by
  simp only [selectionSymmetryHull, mem_iInter, mem_preimage]
  exact ⟨fun h m => ⟨h m false, h m true⟩, fun h m neg => by cases neg; exact (h m).1; exact (h m).2⟩

/-- The hull uses the measure-preserving actions already supplied by the shell law. -/
theorem selectionSymmetryHullStmt_cond : selectionSymmetryHullStmt := by
  intro d gamma cstar P hP A hA hprob
  have hmp (m : ℤ) (neg : Bool) :
      MeasurePreserving
        (fun j => if neg then ShellField.negateSequence (Shell.dilate gamma m j)
          else Shell.dilate gamma m j) P.toMeasure P.toMeasure := by
    cases neg
    · exact Shell.measurePreserving_dilate hP m
    · exact (Shell.measurePreserving_negate hP).comp (Shell.measurePreserving_dilate hP m)
  have hmeas : MeasurableSet (selectionSymmetryHull gamma A) :=
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun neg => (hmp m neg).measurable hA
  refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
  · apply (mem_ae_iff_prob_eq_one hmeas).mp
    change ∀ᵐ j ∂P.toMeasure, j ∈ selectionSymmetryHull gamma A
    simp only [selectionSymmetryHull, mem_iInter, ae_all_iff]
    intro m neg
    exact (mem_ae_iff_prob_eq_one ((hmp m neg).measurable hA)).mpr
      ((hmp m neg).measure_preimage hA.nullMeasurableSet |>.trans hprob)
  · intro j hj
    simpa only [Shell.dilate_zero] using ((mem_selectionSymmetryHull.mp hj) 0).1
  · intro j
    rw [mem_selectionSymmetryHull, mem_selectionSymmetryHull]
    simp only [Shell.dilate_negate, gridNegate_involutive _, and_comm]
  · intro l
    ext j
    rw [mem_preimage, mem_selectionSymmetryHull, mem_selectionSymmetryHull]
    simp only [Shell.dilate_dilate]
    exact ⟨fun h m => by simpa only [sub_add_cancel] using h (m - l), fun h m => h (m + l)⟩

end SpontaneousStochasticity.SelectionGrid
