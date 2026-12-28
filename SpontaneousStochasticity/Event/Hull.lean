module

public import SpontaneousStochasticity.Interfaces.Event

/-! # Structural properties of the final event -/

public section

namespace SpontaneousStochasticity.Event

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect
open scoped ENNReal

private theorem event_mem_hull {d : ℕ} {gamma : ℝ} {A : Set (ShellSequence d)}
    {j : ShellSequence d} :
    j ∈ selectionSymmetryHull gamma A ↔
      ∀ (m : ℤ) (neg : Bool),
        (if neg then ShellField.negateSequence (Shell.dilate gamma m j)
          else Shell.dilate gamma m j) ∈ A := by
  simp only [selectionSymmetryHull, mem_iInter, mem_preimage]

/-- Every sample in the symmetry hull is in the original event. -/
theorem event_symmetryHull_subset {d : ℕ} (gamma : ℝ) (A : Set (ShellSequence d)) :
    selectionSymmetryHull gamma A ⊆ A := by
  intro j hj
  simpa only [Bool.false_eq_true, ite_false, Shell.dilate_zero] using
    (event_mem_hull.mp hj) 0 false

/-- The hull is stable under every triadic dilation, for any base set. -/
theorem event_symmetryHull_dilate {d : ℕ} (gamma : ℝ) (A : Set (ShellSequence d)) (m : ℤ) :
    Shell.dilate gamma m ⁻¹' selectionSymmetryHull gamma A = selectionSymmetryHull gamma A := by
  ext j
  simp only [mem_preimage, event_mem_hull, Shell.dilate_dilate]
  constructor
  · intro hj n neg
    simpa only [sub_add_cancel] using hj (n - m) neg
  · intro hj n neg
    exact hj (n + m) neg

private theorem event_negate_negate {d : ℕ} (j : ShellSequence d) :
    ShellField.negateSequence (ShellField.negateSequence j) = j := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- The hull is invariant under negation, for any base set. -/
theorem event_symmetryHull_sign {d : ℕ} (gamma : ℝ) (A : Set (ShellSequence d)) :
    SignInvariant (selectionSymmetryHull gamma A) := by
  intro j
  simp only [event_mem_hull, Shell.dilate_negate]
  constructor
  · intro hj m neg
    cases neg
    · simpa [event_negate_negate] using hj m true
    · simpa using hj m false
  · intro hj m neg
    cases neg
    · simpa using hj m true
    · simpa [event_negate_negate] using hj m false

/-- The final common event is invariant under every integer triadic dilation. -/
theorem limitCovarianceAStmt_cond : limitCovarianceAStmt := by
  intro d gamma a occ S D
  dsimp only [omegaStar]
  exact event_symmetryHull_dilate gamma _

/-- The final event is a subset of the occupation event. -/
theorem event_omegaStar_subset_occ {d : ℕ} (gamma a : ℝ) (occ : Set (ShellSequence d))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)) :
    omegaStar gamma a occ S D ⊆ occ :=
  (event_symmetryHull_subset gamma _).trans fun _ hj => hj.1.1

/-- For each fixed shift, almost every sample and its translate lie in a full event. -/
theorem event_ae_mem_and_translate {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (z : Vec d) :
    ∀ᵐ j ∂P.toMeasure, j ∈ A ∧ ShellField.translateSequence z j ∈ A := by
  have hj : ∀ᵐ j ∂P.toMeasure, j ∈ A := (mem_ae_iff_prob_eq_one hA).mpr hfull
  exact hj.and ((Shell.measurePreserving_translate hP z).quasiMeasurePreserving.ae hj)

end SpontaneousStochasticity.Event
