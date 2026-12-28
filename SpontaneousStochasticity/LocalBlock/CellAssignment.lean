module

public import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import Mathlib.Tactic.Linarith

/-! # Child indices within a local pairing cell

In child lattice units the parent has odd side `2 * M + 1`. Its
half-open carrier contains exactly the translate of the corresponding
centered integer grid.
-/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- Child indices assigned to a parent of odd side, in child lattice units. -/
@[expose] def localBlock_childIndices {d : ℕ} (M : ℕ) (a : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (localBlock_parentGrid d M).map
    ⟨fun l => l + fun i => (2 * (M : ℤ) + 1) * a i,
      fun _ _ he => add_right_cancel he⟩

private theorem localBlock_halfOpen_mem_iff {M : ℕ} {a l : ℤ} :
    (2 * (M : ℝ) + 1) * (a : ℝ) - (2 * (M : ℝ) + 1) / 2 ≤ (l : ℝ) ∧
      (l : ℝ) < (2 * (M : ℝ) + 1) * (a : ℝ) + (2 * (M : ℝ) + 1) / 2 ↔
    -(M : ℤ) ≤ l - (2 * (M : ℤ) + 1) * a ∧
      l - (2 * (M : ℤ) + 1) * a ≤ (M : ℤ) := by
  let k := l - (2 * (M : ℤ) + 1) * a
  have hk : (k : ℝ) = (l : ℝ) - (2 * (M : ℝ) + 1) * (a : ℝ) := by
    dsimp only [k]
    push_cast
    rfl
  change _ ↔ -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)
  constructor
  · intro ⟨hlo, hhi⟩
    have hl : (-(M : ℝ) - 1) < (k : ℝ) := by rw [hk]; linarith only [hlo]
    have hu : (k : ℝ) < (M : ℝ) + 1 := by rw [hk]; linarith only [hhi]
    have hl' : -(M : ℤ) - 1 < k := by exact_mod_cast hl
    have hu' : k < (M : ℤ) + 1 := by exact_mod_cast hu
    omega
  · intro ⟨hlo, hhi⟩
    have hl : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
    have hu : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
    rw [hk] at hl hu
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The assigned indices characterize membership in the half-open parent cell. -/
theorem localBlock_mem_childIndices {d M : ℕ} {a l : Fin d → ℤ} :
    l ∈ localBlock_childIndices M a ↔
      ∀ i, (2 * (M : ℝ) + 1) * (a i : ℝ) - (2 * (M : ℝ) + 1) / 2 ≤ (l i : ℝ) ∧
        (l i : ℝ) < (2 * (M : ℝ) + 1) * (a i : ℝ) + (2 * (M : ℝ) + 1) / 2 := by
  rw [localBlock_childIndices, Finset.mem_map]
  change (∃ r ∈ localBlock_parentGrid d M,
    r + (fun i => (2 * (M : ℤ) + 1) * a i) = l) ↔ _
  constructor
  · rintro ⟨r, hr, rfl⟩ i
    have hi : -(M : ℤ) ≤ r i ∧ r i ≤ (M : ℤ) := by
      rw [localBlock_parentGrid, Finset.mem_Icc] at hr
      exact ⟨hr.1 i, hr.2 i⟩
    apply localBlock_halfOpen_mem_iff.mpr
    simpa only [Pi.add_apply, add_sub_cancel_right] using hi
  · intro h
    let r : Fin d → ℤ := fun i => l i - (2 * (M : ℤ) + 1) * a i
    refine ⟨r, ?_, ?_⟩
    · rw [localBlock_parentGrid, Finset.mem_Icc]
      exact ⟨fun i => (localBlock_halfOpen_mem_iff.mp (h i)).1,
        fun i => (localBlock_halfOpen_mem_iff.mp (h i)).2⟩
    · funext i
      exact sub_add_cancel _ _

/-- The child count is invariant under translation of the parent. Setting
`2 * M + 1 = 3 ^ (k₁ + 1)` gives the count in the source. -/
theorem localBlock_card_childIndices {d : ℕ} (M : ℕ) (a : Fin d → ℤ) :
    (localBlock_childIndices M a).card = (2 * M + 1) ^ d := by
  rw [localBlock_childIndices, Finset.card_map, localBlock_card_parentGrid]

end SpontaneousStochasticity.LocalBlock
