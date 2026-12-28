module

public import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The finite lattice cover used in the upper-shell event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- The centers with spacing a in the centered cube of odd side count.
Each point of that cube lies within a/2 of its assigned center in every
coordinate, hence it lies in the enlarged fine window of side 3a. -/
theorem localBlock_upperCenters_cover {d : ℕ} (N : ℕ) {a : ℝ} (ha : 0 < a) :
    let R := (2 * (N : ℝ) + 1) * a
    let y (l : Fin d → ℤ) : Vec d := a • fun i => (l i : ℝ)
    ∀ x ∈ openCube (0 : Vec d) R,
      ∃ l ∈ localBlock_parentGrid d N, x ∈ openCube (y l) (3 * a) := by
  intro R y x hx
  let l (i : Fin d) : ℤ := ⌊x i / a + 1 / 2⌋
  have hxD (i : Fin d) : -(N : ℝ) - 1 / 2 < x i / a ∧ x i / a < (N : ℝ) + 1 / 2 := by
    have hh := Set.mem_pi.1 hx i (Set.mem_univ _)
    change 0 - R / 2 < x i ∧ x i < 0 + R / 2 at hh
    constructor
    · apply (lt_div_iff₀ ha).2
      dsimp only [R] at hh
      linarith only [hh.1]
    · apply (div_lt_iff₀ ha).2
      dsimp only [R] at hh
      linarith only [hh.2]
  have hl (i : Fin d) : -(N : ℤ) ≤ l i ∧ l i ≤ (N : ℤ) := by
    have hLo : (-(N : ℤ) : ℝ) ≤ x i / a + 1 / 2 := by
      push_cast
      linarith only [(hxD i).1]
    have hHi : x i / a + 1 / 2 < ((N : ℤ) + 1 : ℤ) := by
      push_cast
      linarith only [(hxD i).2]
    exact ⟨Int.le_floor.2 (by push_cast; exact hLo), Int.lt_add_one_iff.mp (Int.floor_lt.2 hHi)⟩
  refine ⟨l, ?_, ?_⟩
  · rw [localBlock_parentGrid, Finset.mem_Icc]
    exact ⟨fun i => (hl i).1, fun i => (hl i).2⟩
  · apply Set.mem_pi.2
    intro i _
    have hfloor := Int.floor_le (x i / a + 1 / 2)
    have hlt := Int.lt_floor_add_one (x i / a + 1 / 2)
    have hlow : a * (l i : ℝ) - a / 2 ≤ x i := by
      have hh : (l i : ℝ) - 1 / 2 ≤ x i / a := by
        dsimp only [l]
        linarith only [hfloor]
      have hs := (le_div_iff₀ ha).mp hh
      linarith only [hs]
    have hhigh : x i < a * (l i : ℝ) + a / 2 := by
      have hh : x i / a < (l i : ℝ) + 1 / 2 := by
        dsimp only [l]
        linarith only [hlt]
      have hs := (div_lt_iff₀ ha).mp hh
      linarith only [hs]
    change a * (l i : ℝ) - (3 * a) / 2 < x i ∧ x i < a * (l i : ℝ) + (3 * a) / 2
    exact ⟨by linarith only [ha, hlow], by linarith only [ha, hhigh]⟩

/-- An odd-count cube contains exactly the centered lattice grid. -/
theorem localBlock_upperCenters_mem_iff {d : ℕ} (N : ℕ) {a : ℝ} (ha : 0 < a)
    (l : Fin d → ℤ) :
    (a • (fun i => (l i : ℝ))) ∈ openCube (0 : Vec d) ((2 * (N : ℝ) + 1) * a) ↔
      l ∈ localBlock_parentGrid d N := by
  rw [localBlock_parentGrid, Finset.mem_Icc]
  constructor
  · intro hm
    have h (i : Fin d) : -(N : ℤ) ≤ l i ∧ l i ≤ (N : ℤ) := by
      have hi := Set.mem_pi.1 hm i (Set.mem_univ _)
      change 0 - ((2 * (N : ℝ) + 1) * a) / 2 < a * (l i : ℝ) ∧
        a * (l i : ℝ) < 0 + ((2 * (N : ℝ) + 1) * a) / 2 at hi
      have h₀ : (-((N : ℤ) + 1) : ℤ) < l i := by
        have hR : -((N : ℝ) + 1) < (l i : ℝ) := by
          apply lt_of_mul_lt_mul_left _ ha.le
          linarith only [hi.1, ha]
        exact_mod_cast hR
      have h₁ : l i < (N : ℤ) + 1 := by
        have hR : (l i : ℝ) < (N : ℝ) + 1 := by
          apply lt_of_mul_lt_mul_left _ ha.le
          linarith only [hi.2, ha]
        exact_mod_cast hR
      omega
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · intro ⟨h₀, h₁⟩
    apply Set.mem_pi.2
    intro i _
    change 0 - ((2 * (N : ℝ) + 1) * a) / 2 < a * (l i : ℝ) ∧
      a * (l i : ℝ) < 0 + ((2 * (N : ℝ) + 1) * a) / 2
    have h₀' := mul_le_mul_of_nonneg_left
      (show -(N : ℝ) ≤ (l i : ℝ) by exact_mod_cast h₀ i) ha.le
    have h₁' := mul_le_mul_of_nonneg_left
      (show (l i : ℝ) ≤ (N : ℝ) by exact_mod_cast h₁ i) ha.le
    exact ⟨by linarith only [h₀', ha], by linarith only [h₁', ha]⟩

end SpontaneousStochasticity.LocalBlock
