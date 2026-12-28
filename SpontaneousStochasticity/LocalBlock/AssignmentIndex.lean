module

public import SpontaneousStochasticity.LocalBlock.CellAssignment
import Mathlib.Algebra.Group.Int.Even

/-! # The unique parent of each child center -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- The half-open parent index of an integer child index. Both indices use
child lattice units, so the parent side is the odd integer `2 * M + 1`. -/
@[expose] def localBlock_parentIndex {d : ℕ} (M : ℕ) (l : Fin d → ℤ) : Fin d → ℤ :=
  fun i => (l i + (M : ℤ)) / (2 * (M : ℤ) + 1)

/-- The child lattice center selected by integer division belongs to the
source's half-open parent. -/
theorem localBlock_mem_parentIndex {d : ℕ} (M : ℕ) (l : Fin d → ℤ) :
    l ∈ localBlock_childIndices M (localBlock_parentIndex M l) := by
  let a := localBlock_parentIndex M l
  let L : ℤ := 2 * (M : ℤ) + 1
  let r : Fin d → ℤ := fun i => (l i + (M : ℤ)) % L - (M : ℤ)
  have hL : 0 < L := by dsimp [L]; omega
  have hr : r ∈ localBlock_parentGrid d M := by
    rw [localBlock_parentGrid, Finset.mem_Icc]
    constructor
    · intro i
      have h := Int.emod_nonneg (l i + (M : ℤ)) hL.ne'
      change -(M : ℤ) ≤ r i
      dsimp only [r]
      omega
    · intro i
      have h := Int.emod_lt_of_pos (l i + (M : ℤ)) hL
      change r i ≤ (M : ℤ)
      dsimp only [r, L] at h ⊢
      omega
  rw [localBlock_childIndices, Finset.mem_map]
  refine ⟨r, hr, ?_⟩
  funext i
  change r i + L * a i = l i
  have h := (add_comm _ _).trans (Int.mul_ediv_add_emod (l i + (M : ℤ)) L)
  change (l i + (M : ℤ)) % L + L * a i = l i + (M : ℤ) at h
  dsimp only [r]
  omega

/-- Assignment to half-open cells is unique. -/
theorem localBlock_parentIndex_eq_of_mem {d M : ℕ} {l a : Fin d → ℤ}
    (hl : l ∈ localBlock_childIndices M a) : localBlock_parentIndex M l = a := by
  funext i
  have ha := localBlock_mem_childIndices.mp hl i
  have hb := localBlock_mem_childIndices.mp (localBlock_mem_parentIndex M l) i
  let R : ℝ := 2 * (M : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hr₁ : R * ((localBlock_parentIndex M l i : ℤ) : ℝ) - R / 2 ≤ (l i : ℝ) ∧
      (l i : ℝ) < R * ((localBlock_parentIndex M l i : ℤ) : ℝ) + R / 2 := hb
  have hr₂ : R * (a i : ℝ) - R / 2 ≤ (l i : ℝ) ∧
      (l i : ℝ) < R * (a i : ℝ) + R / 2 := ha
  have hlt : R * ((localBlock_parentIndex M l i : ℤ) : ℝ) < R * ((a i : ℝ) + 1) := by
    rw [mul_add, mul_one]
    linarith only [hr₁.1, hr₂.2]
  have hgt : R * (a i : ℝ) < R * (((localBlock_parentIndex M l i : ℤ) : ℝ) + 1) := by
    rw [mul_add, mul_one]
    linarith only [hr₁.2, hr₂.1]
  have hlo : localBlock_parentIndex M l i < a i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_left hlt hR.le
  have hhi : a i < localBlock_parentIndex M l i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_left hgt hR.le
  omega

/-- A nonnegative triadic scale ratio is odd and hence has the number
of cells in a centered integer grid. -/
theorem localBlock_exists_odd_triadic_ratio (n : ℤ) (hn : 0 ≤ n) :
    ∃ N : ℕ, 2 * (N : ℝ) + 1 = (3 : ℝ) ^ n := by
  have ho : Odd ((3 : ℕ) ^ n.toNat) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  obtain ⟨N, hN⟩ := ho
  refine ⟨N, ?_⟩
  rw [← Int.toNat_of_nonneg hn, zpow_natCast]
  exact_mod_cast hN.symm

end SpontaneousStochasticity.LocalBlock
