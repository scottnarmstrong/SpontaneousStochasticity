module

public import SpontaneousStochasticity.Interfaces.Gridselect

/-! # Least simultaneous grid scale gaps -/

public section

namespace SpontaneousStochasticity.SelectionGrid

open Interfaces.Gridselect MeasureTheory Set
open scoped ENNReal

theorem limitGridGapExistsUnique : limitGridGapExistsUniqueStmt := by
  intro d c _ m _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((8 * d * m.natAbs : ℝ) / c)
    (show (1 : ℝ) < 3 by norm_num)
  have he : ∃ k : ℕ, d + 3 ≤ k ∧ (8 * d * m.natAbs : ℝ) / c ≤ (3 : ℝ) ^ k :=
    ⟨max (d + 3) n, le_max_left _ _, hn.le.trans (pow_right_mono₀ (by norm_num) (le_max_right _ _))⟩
  let k := Nat.find he
  have hk : isLimitGridGap d c m k := ⟨Nat.find_spec he, fun _ h => Nat.find_min' he h⟩
  exact ⟨k, hk, fun _ hj => hj.unique hk⟩

private theorem gridFailureBound {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    {A : Set α} (hA : MeasurableSet A) {e : ℝ≥0∞}
    (h : 1 - e ≤ P.toMeasure A) : P.toMeasure Aᶜ ≤ e := by
  rw [measure_compl hA (measure_ne_top _ _), measure_univ]
  exact tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp h)

/-- The gap bound uses only the supplied single-cube probability estimates. -/
theorem limitKmStmt_cond : limitKmStmt := by
  intro d hd c hc _
  let C : ℝ := (3 : ℝ) ^ (d + 3) + 3 * (8 * d / c)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro P A hA m hm k hk
  obtain ⟨⟨hdk, hlow⟩, hmin⟩ := hk
  have hm1 : 1 ≤ (m.natAbs : ℝ) := by
    exact_mod_cast (show 1 ≤ m.natAbs by omega)
  refine ⟨hlow, ?_, ?_⟩
  · by_cases he : k = d + 3
    · rw [he]
      calc
        _ ≤ (3 : ℝ) ^ (d + 3) * m.natAbs := le_mul_of_one_le_right (by positivity) hm1
        _ ≤ C * m.natAbs := by dsimp [C]; gcongr; linarith [show 0 ≤ 3 * (8 * (d : ℝ) / c) by positivity]
    · have hprev : ¬ (8 * d * m.natAbs : ℝ) / c ≤ (3 : ℝ) ^ (k - 1) := by
        intro h
        have hcontra := hmin (show k - 1 ∈ _ from ⟨by omega, h⟩)
        omega
      have hnext : k - 1 + 1 = k := by omega
      calc
        (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by rw [← pow_succ, hnext]
        _ ≤ ((8 * d * m.natAbs : ℝ) / c) * 3 := mul_le_mul_of_nonneg_right (lt_of_not_ge hprev).le (by norm_num)
        _ = (3 * (8 * d / c)) * m.natAbs := by ring
        _ ≤ C * m.natAbs := by dsimp [C]; gcongr; linarith [show 0 ≤ (3 : ℝ) ^ (d + 3) by positivity]
  · intro z hz
    have hgap : m - limitGridInnerScale m k = (k : ℤ) := by
      unfold limitGridInnerScale
      omega
    obtain ⟨hmeas, hprob⟩ := hA m (limitGridInnerScale m k) (by rw [hgap]; exact_mod_cast hdk) z hz
    rw [hgap, zpow_natCast] at hprob
    have hexp : Real.exp (-c * (3 : ℝ) ^ k) ≤ Real.exp (-(8 * d * m.natAbs : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hmul := (div_le_iff₀ hc).mp hlow
      rw [mul_comm ((3 : ℝ) ^ k) c] at hmul
      linarith only [hmul]
    have hbound := (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hexp) 1).trans hprob
    exact ⟨hbound, gridFailureBound P hmeas hbound⟩

end SpontaneousStochasticity.SelectionGrid
