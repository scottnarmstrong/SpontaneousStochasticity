module

public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
import SpontaneousStochasticity.Shell.Actions

/-! # Intersections for a fixed inviscid family -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter CurrentResults
open Interfaces.Closed Interfaces.Tight Interfaces.Event

variable {d : ℕ} {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A finite intersection of probability-one events still has probability one. -/
theorem full_inter {B E : Set (ShellSequence d)}
    (hm : MeasurableSet B) (hf : P.toMeasure B = 1)
    (hn : MeasurableSet E) (he : P.toMeasure E = 1) : P.toMeasure (B ∩ E) = 1 :=
  (mem_ae_iff_prob_eq_one (hm.inter hn)).mp
    (inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hf) ((mem_ae_iff_prob_eq_one hn).mpr he))

/-- Keep the assertions at both signs while shrinking a supplied event. -/
theorem signed_core {c : ℝ} (hP : ShellLaw d γ c P) {A E : Set (ShellSequence d)}
    (hs : SignInvariant A) (hm : MeasurableSet A) (hf : P.toMeasure A = 1)
    (hn : MeasurableSet E) (he : P.toMeasure E = 1) :
    ∃ B, B ⊆ A ∩ E ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  let neg := ShellField.negateSequence (d := d)
  have h := Shell.measurePreserving_negate hP
  have hn' := hn.preimage h.measurable
  have he' := (h.measure_preimage hn.nullMeasurableSet).trans he
  refine ⟨A ∩ (E ∩ neg ⁻¹' E), fun _ hj => ⟨hj.1, hj.2.1⟩, ?_, hm.inter (hn.inter hn'),
    full_inter hm hf (hn.inter hn') (full_inter hn he hn' he')⟩
  intro j
  have heq : neg (neg j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [neg, ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  simp only [Set.mem_inter_iff, Set.mem_preimage, neg, hs j, show
    ShellField.negateSequence (ShellField.negateSequence j) = j from heq]
  exact and_congr_right fun _ => and_comm

end SpontaneousStochasticity.Deductions.Current
