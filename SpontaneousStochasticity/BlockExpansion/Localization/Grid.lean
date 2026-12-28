module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.LocalBlock.AssignmentIndex

/-! # Counting fine lattice points in open triadic cubes -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open Homogenization LocalBlock

variable {d : ℕ}

@[expose] noncomputable def point (j : ℤ) (a : Fin d → ℤ) : Vec d :=
  (3 : ℝ) ^ j • fun i => (a i : ℝ)

theorem point_injective (j : ℤ) : Function.Injective (point (d := d) j) := by
  intro l l' h
  funext i
  have he := congrFun h i
  change (3 : ℝ) ^ j * (l i : ℝ) = (3 : ℝ) ^ j * (l' i : ℝ) at he
  exact_mod_cast mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)) he

private theorem strict_lower {M : ℕ} {a l : ℤ}
    (h : (2 * (M : ℝ) + 1) * (a : ℝ) - (2 * (M : ℝ) + 1) / 2 ≤ (l : ℝ)) :
    (2 * (M : ℝ) + 1) * (a : ℝ) - (2 * (M : ℝ) + 1) / 2 < (l : ℝ) := by
  have hu : (2 * (M : ℝ) + 1) * (a : ℝ) - M - 1 < (l : ℝ) := by linarith
  have hv : (2 * (M : ℤ) + 1) * a - M - 1 < l := by exact_mod_cast hu
  have hw : (2 * (M : ℤ) + 1) * a - M ≤ l := by omega
  have hx : (2 * (M : ℝ) + 1) * (a : ℝ) - M ≤ (l : ℝ) := by exact_mod_cast hw
  linarith only [hx]

private theorem point_mem {i j : ℤ} {M : ℕ}
    (hr : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (j-i)) (a l : Fin d → ℤ) :
    point i l ∈ cube (point j a) j ↔ l ∈ localBlock_childIndices M a := by
  have he : (3 : ℝ) ^ j = (3 : ℝ) ^ i * (2 * (M : ℝ) + 1) := by
    rw [hr, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
  have hp : 0 < (3 : ℝ) ^ i := by positivity
  rw [localBlock_mem_childIndices, cube, openCube, Set.mem_pi]
  simp only [Set.mem_univ, forall_const, Set.mem_Ioo, point, Pi.smul_apply, smul_eq_mul, he,
    mul_assoc, mul_div_assoc, ← mul_sub, ← mul_add, mul_lt_mul_iff_right₀ hp]
  exact ⟨fun h t => ⟨(h t).1.le, (h t).2⟩, fun h t => ⟨strict_lower (h t).1, (h t).2⟩⟩

/-- Each fine lattice point lies in exactly one open coarse cell. -/
theorem unique_cell {i j : ℤ} (h : i ≤ j) {y : Vec d} (hy : OnGrid i y) :
    ∃! x, OnGrid j x ∧ y ∈ cube x j := by
  obtain ⟨M, hM⟩ := localBlock_exists_odd_triadic_ratio (j-i) (by omega)
  obtain ⟨l, rfl⟩ := hy
  refine ⟨point j (localBlock_parentIndex M l), ⟨⟨_, rfl⟩,
    (point_mem hM _ l).2 (localBlock_mem_parentIndex M l)⟩, ?_⟩
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  exact congrArg (point j) (localBlock_parentIndex_eq_of_mem ((point_mem hM a l).1 ha)).symm

/-- A coarse cube contains the full product of centered residue classes. -/
theorem cell_count {i j : ℤ} (h : i ≤ j) {x : Vec d} (hx : OnGrid j x) :
    ∃ G : Finset (Vec d), (∀ y, y ∈ G ↔ OnGrid i y ∧ y ∈ cube x j) ∧
      G.card = 3 ^ (d * (j-i).toNat) := by
  classical
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨M, hM⟩ := localBlock_exists_odd_triadic_ratio (j-i) (by omega)
  refine ⟨(localBlock_childIndices M a).image (point i), fun y => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨_, rfl⟩, (point_mem hM a l).2 hl⟩
    · rintro ⟨⟨l, rfl⟩, hl⟩
      exact ⟨l, (point_mem hM a l).1 hl, rfl⟩
  · have hn : 2 * M + 1 = 3 ^ (j-i).toNat := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ j-i by omega), zpow_natCast] at hM
      exact_mod_cast hM
    rw [Finset.card_image_of_injective _ (point_injective i), localBlock_card_childIndices,
      hn, ← pow_mul, Nat.mul_comm]

end SpontaneousStochasticity.BlockExpansion.Localization
