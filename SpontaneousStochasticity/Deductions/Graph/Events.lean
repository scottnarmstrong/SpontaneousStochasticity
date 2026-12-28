module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
import SpontaneousStochasticity.Shell.Actions

/-! # Common signed probability-one events -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open Interfaces.Closed
open scoped ENNReal

theorem signed_intersection {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) {B E : Set (ShellSequence d)}
    (hs : SignInvariant B) (hm : MeasurableSet B) (hp : P.toMeasure B = 1)
    (hEm : MeasurableSet E) (hEp : P.toMeasure E = 1) :
    let S := B ∩ (E ∩ ShellField.negateSequence ⁻¹' E)
    SignInvariant S ∧ MeasurableSet S ∧ P.toMeasure S = 1 := by
  intro S
  have hn := Shell.measurePreserving_negate hP
  have hnm := hEm.preimage hn.measurable
  have hnp := (hn.measure_preimage hEm.nullMeasurableSet).trans hEp
  have hSm : MeasurableSet S := hm.inter (hEm.inter hnm)
  refine ⟨fun j => ?_, hSm, (mem_ae_iff_prob_eq_one hSm).mp ?_⟩
  · have he : ShellField.negateSequence (ShellField.negateSequence j) = j := by
      funext i
      apply ShellField.ext
      intro x
      simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, hs j, he]
    exact and_congr_right fun _ => and_comm
  · exact inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hp)
      (inter_mem ((mem_ae_iff_prob_eq_one hEm).mpr hEp) ((mem_ae_iff_prob_eq_one hnm).mpr hnp))

/-- The convergence event for finite products supplied by Proposition 7.3. -/
theorem closed_event (hl : latticeStmt) (hi : iteratesStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
      ∀ γ : ℝ, ∀ h : 0 < γ ∧ γ ≤ g.1, ∀ P : ProbabilityMeasure (ShellSequence d),
        ShellLaw d γ c P →
        ∃ E, isClosedCubeEvent hd ⟨h.1, h.2.trans g.2.2⟩ P E := by
  obtain ⟨κ, hκ, g, h⟩ := hl d c hd hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  obtain ⟨E, hm, hp, he, hj⟩ := h γ hγ P hP
  have hk := hκ.1
  exact ⟨E, hi d hd γ _ (κ / (4 * (d : ℝ))) (by positivity) P E hm hp he hj⟩

end SpontaneousStochasticity.Deductions.Graph
