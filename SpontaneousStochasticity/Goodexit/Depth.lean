module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Least eventual depth of the bad-path tests

The depth counts from one, in keeping with the paper's convention for
natural numbers. An unbounded set of failing levels has infinite depth.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Set

variable {Ω : Type*}

/-- The first positive depth at which all the bad-path tests pass. -/
@[expose] noncomputable def exitFailureDepth (bad : ℕ → Set Ω) (ω : Ω) : ℕ∞ := by
  classical
  exact ⨆ k : ℕ, if 1 ≤ k ∧ ω ∈ bad k then ((k + 1 : ℕ) : ℕ∞) else 1

/-- Sublevels characterize the least eventual depth, including when there
is no finite depth. -/
theorem exitFailureDepth_le_iff (bad : ℕ → Set Ω) (ω : Ω) (N : ℕ) :
    exitFailureDepth bad ω ≤ (N : ℕ∞) ↔
      1 ≤ N ∧ ∀ k : ℕ, N ≤ k → ω ∉ bad k := by
  classical
  rw [exitFailureDepth, iSup_le_iff]
  constructor
  · intro h
    have hN : 1 ≤ N := by
      have hzero := h 0
      simp only [not_le_of_gt Nat.zero_lt_one, false_and, ite_false] at hzero
      exact_mod_cast hzero
    refine ⟨hN, fun k hk hmem => ?_⟩
    have hk' := h k
    rw [ite_eq_left ⟨hN.trans hk, hmem⟩, ENat.natCast_le_natCast] at hk'
    omega
  · rintro ⟨hN, hgood⟩ k
    split
    · rename_i hbad
      have hk : k < N := lt_of_not_ge (fun hk => hgood k hk hbad.2)
      exact ENat.natCast_le_natCast.mpr hk
    · exact_mod_cast hN

/-- The superlevel event at a positive index is the union of failed tests
at that index and all subsequent indices. -/
theorem exitFailureDepth_tail_event (bad : ℕ → Set Ω) {N : ℕ} (hN : 1 ≤ N) :
    {ω | (N : ℕ∞) < exitFailureDepth bad ω} = ⋃ k : ℕ, ⋃ _ : N ≤ k, bad k := by
  classical
  ext ω
  simp only [mem_ofPred_eq, lt_iff_not_ge, exitFailureDepth_le_iff, hN, true_and,
    not_forall, not_not, mem_iUnion]

private theorem exitFailureDepth_measurable_sublevel [MeasurableSpace Ω] {bad : ℕ → Set Ω}
    (hbad : ∀ k, MeasurableSet (bad k)) (N : ℕ) :
    MeasurableSet {ω | exitFailureDepth bad ω ≤ (N : ℕ∞)} := by
  cases N with
  | zero =>
      have he : {ω | exitFailureDepth bad ω ≤ ((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, exitFailureDepth_le_iff, not_le_of_gt Nat.zero_lt_one, false_and,
          mem_empty_iff_false]
      rw [he]
      exact MeasurableSet.empty
  | succ N =>
      rw [show {ω | exitFailureDepth bad ω ≤ ((N + 1 : ℕ) : ℕ∞)} =
        {ω | ((N + 1 : ℕ) : ℕ∞) < exitFailureDepth bad ω}ᶜ by ext ω; simp]
      rw [exitFailureDepth_tail_event bad (Nat.succ_pos N)]
      exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hbad k).compl

/-- Countable measurable crossing tests give a measurable depth. -/
theorem exitFailureDepth_measurable [MeasurableSpace Ω] {bad : ℕ → Set Ω}
    (hbad : ∀ k, MeasurableSet (bad k)) : Measurable (exitFailureDepth bad) := by
  apply ENat.measurable_iff.mpr
  intro N
  cases N with
  | zero =>
      have h := exitFailureDepth_measurable_sublevel hbad 0
      convert h using 1
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero]
  | succ N =>
      have he : exitFailureDepth bad ⁻¹' {((N + 1 : ℕ) : ℕ∞)} =
          {ω | exitFailureDepth bad ω ≤ ((N + 1 : ℕ) : ℕ∞)} \
            {ω | exitFailureDepth bad ω ≤ (N : ℕ∞)} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
        cases h : exitFailureDepth bad ω with
        | top =>
            simp only [ENat.top_ne_natCast, top_le_iff, ENat.natCast_ne_top, false_and]
        | coe k =>
            simp only [ENat.natCast_inj, ENat.natCast_le_natCast]
            omega
      rw [he]
      exact (exitFailureDepth_measurable_sublevel hbad _).diff
        (exitFailureDepth_measurable_sublevel hbad _)

end SpontaneousStochasticity.Goodexit
