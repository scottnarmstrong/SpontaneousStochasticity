module

public import Algsuperdiff.Section4.Provider.Regularity.MinimalScaleX
import Algsuperdiff.Section4.Provider.MinimalScale.ZScores

/-! # The least separation depth for the two ABK tests

The windows of positive length in §3.5 are tested using the two scores
from ABK Proposition 4.8. The floor is one, including when every window passes.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.MinimalScale
open Algsuperdiff.Section4.Provider.Regularity MeasureTheory

variable {d : ℕ}

/-- One more than the last positive failing length, with floor one and with
unbounded failures giving infinite depth. -/
@[expose] noncomputable def separationDepth (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (j : Cutoff.CutoffSample d) : ℕ∞ :=
  max 1 (Probability.minimalScaleEN (fun l j =>
    1 ≤ l ∧
      (badCesaro M stepOneSEighth delta stepOneSEighth_pos m l j ∨
        badDensity M stepOneSEighth delta stepOneSEighth_pos m l j)) j)

/-- The one-sign depth is the least positive extended natural whose
subsequent finite windows pass both tests. -/
theorem separationDepth_le_iff (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (j : Cutoff.CutoffSample d) (Z : ℕ∞) :
    separationDepth M delta m j ≤ Z ↔
      1 ≤ Z ∧ ∀ l : ℕ, 1 ≤ l → Z ≤ (l : ℕ∞) →
        GoodScaleWindows M stepOneSEighth delta stepOneSEighth_pos (m - (l : ℤ)) m j := by
  have hwindow (l : ℕ) :
      GoodScaleWindows M stepOneSEighth delta stepOneSEighth_pos (m - (l : ℤ)) m j ↔
        ¬ (badCesaro M stepOneSEighth delta stepOneSEighth_pos m l j ∨
           badDensity M stepOneSEighth delta stepOneSEighth_pos m l j) := by
    simp only [not_or, badCesaro, badDensity, not_lt, cesaroScore_eq_iSup,
      densityScore_eq_iSup]
    rfl
  simp only [separationDepth, max_le_iff]
  constructor
  · rintro ⟨hpos, hdepth⟩
    refine ⟨hpos, fun l hl hZ => (hwindow l).2 fun hbad => ?_⟩
    exact Probability.minimalScaleEN_not_bad_of_le (hdepth.trans hZ) ⟨hl, hbad⟩
  · rintro ⟨hpos, htests⟩
    refine ⟨hpos, ?_⟩
    unfold Probability.minimalScaleEN
    refine iSup₂_le fun l hbad => ?_
    by_contra! h
    obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hKl : Z ≤ (l : ℕ∞) := by
      rw [← hK, Nat.cast_le]
      rw [← hK, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt] at h
      omega
    exact (hwindow l).1 (htests l hbad.1 hKl) hbad.2

/-- Countability of the tested windows gives measurability on the ABK carrier. -/
theorem measurable_separationDepth (M : ABKModel d) (delta : ℝ) (m : ℤ) :
    Measurable (separationDepth M delta m) := by
  apply (Measurable.of_discrete (f := fun z : ℕ∞ => max 1 z)).comp
  apply Probability.measurable_minimalScaleEN
  intro l
  obtain h | h := le_or_gt 1 l
  · simp only [h, true_and]
    exact (measurableSet_badCesaro M stepOneSEighth delta stepOneSEighth_pos m l).union
      (measurableSet_badDensity M stepOneSEighth delta stepOneSEighth_pos m l)
  · simp only [not_le_of_gt h, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

/-- Any supplied witness of the ABK windows dominates the explicit depth,
after imposing the paper's floor of one. -/
theorem separationDepth_le_of_windows (M : ABKModel d) (delta : ℝ) (m : ℤ)
    (j : Cutoff.CutoffSample d) {Z : ℕ∞}
    (hZ : ∀ n : ℤ, n ≤ m → Z ≤ ((m - n).toNat : ℕ∞) →
      GoodScaleWindows M stepOneSEighth delta stepOneSEighth_pos n m j) :
    separationDepth M delta m j ≤ max 1 Z := by
  refine (separationDepth_le_iff M delta m j _).2 ⟨le_max_left _ _, ?_⟩
  intro l _ hl
  apply hZ _ (by omega)
  rw [toNat_sub_sub]
  exact (le_max_right _ _).trans hl

end SpontaneousStochasticity.CutoffRegularity
