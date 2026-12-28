module

public import SpontaneousStochasticity.UniformRates.Whitney.Test

/-! # Cells meeting the boundary layers and their disjoint central cubes -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Interfaces.Dirmean Set

variable {d : ℕ} {M : ℕ+} {n : ℤ} {C : ℝ} {χ : Vec d → ℝ} {z : Vec d}

/-- The center at lattice spacing one third of the cell side. -/
@[expose] noncomputable def center (n : ℤ) (k : Fin d → ℤ) : Vec d :=
  fun j => (3 : ℝ) ^ (n - 1) * (k j : ℝ)

theorem subcube {a b : ℝ} (h : a ≤ b) (z : Vec d) : openCube z a ⊆ openCube z b := by
  intro x hx j _
  have hj : z j - a / 2 < x j ∧ x j < z j + a / 2 := hx j (mem_univ _)
  change z j - b / 2 < x j ∧ x j < z j + b / 2
  constructor <;> linarith only [hj.1, hj.2, h]

private theorem close_coords {x y : Vec d} (hx : x ∈ openCube z ((3 : ℝ) ^ n))
    (hy : y ∈ openCube z ((3 : ℝ) ^ (n+1))) (j : Fin d) :
    x j - 2 * 3 ^ n < y j ∧ y j < x j + 2 * 3 ^ n := by
  rw [side_succ] at hy
  have ha : z j - 3 ^ n / 2 < x j ∧ x j < z j + 3 ^ n / 2 := hx j (mem_univ _)
  have hb : z j - 3 * 3 ^ n / 2 < y j ∧ y j < z j + 3 * 3 ^ n / 2 := hy j (mem_univ _)
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

/-- Every enlarged active cell is inside the parent and misses its inner cube
obtained by removing seventeen cell lengths on each side. -/
theorem active_strip (h : isDirichletCellBump n C χ) (hw : weight M n χ z ≠ 0) :
    openCube z ((3 : ℝ) ^ (n+1)) ⊆
      openCube 0 ((3 : ℝ) ^ (M : ℕ)) \
        openCube 0 ((3 : ℝ) ^ (M : ℕ) - 34 * 3 ^ n) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hw
  change weight M n χ z x ≠ 0 at hx
  have hxW := weight_support h M z (subset_tsupport _ (show x ∈ Function.support _ from hx))
  have hl : faceCutoff M n x - faceCutoff M (n + 1) x ≠ 0 :=
    (mul_ne_zero_iff.mp hx).1
  have hlt := sub_pos.mp (lt_of_le_of_ne (face_diff_bounds M n x).1 hl.symm)
  have hp := face_interior M n x ((face_nonneg M _ x).trans_lt hlt).ne'
  have ha := zpow_pos (by norm_num : (0 : ℝ) < 3) n
  intro y hy
  have hc := close_coords hxW hy
  constructor
  · intro j _
    change 0 - (3 : ℝ) ^ (M : ℕ) / 2 < y j ∧ y j < 0 + (3 : ℝ) ^ (M : ℕ) / 2
    constructor <;> linarith only [(hc j).1, (hc j).2, (hp j).1, (hp j).2, ha]
  · intro hyi
    apply (hlt.trans_le (face_le_one M n x)).ne
    apply face_eq_one
    intro j
    have hj := hyi j (mem_univ _)
    change 0 - ((3 : ℝ) ^ (M : ℕ) - 34 * 3 ^ n) / 2 < y j ∧
      y j < 0 + ((3 : ℝ) ^ (M : ℕ) - 34 * 3 ^ n) / 2 at hj
    rw [side_succ]
    constructor <;> linarith only [(hc j).1, (hc j).2, hj.1, hj.2]

theorem spacing (n : ℤ) : (3 : ℝ) ^ (n - 1) = 3 ^ n / 3 := by
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]

/-- Distinct lattice points have disjoint open cubes of side the lattice spacing. -/
theorem central_disjoint (n : ℤ) (s : Set (Fin d → ℤ)) :
    s.PairwiseDisjoint (fun k => openCube (center n k) ((3 : ℝ) ^ (n - 1))) := by
  intro k _ l _ hkl
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hkl
  funext j
  let a := (3 : ℝ) ^ (n - 1)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a * (k j : ℝ) - a / 2 < x j ∧ x j < a * (k j : ℝ) + a / 2 := hx j (mem_univ _)
  have h₂ : a * (l j : ℝ) - a / 2 < x j ∧ x j < a * (l j : ℝ) + a / 2 := hy j (mem_univ _)
  by_contra hn
  have hb : (1 : ℝ) ≤ |(k j : ℝ) - (l j : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  have hu : a * |(k j : ℝ) - (l j : ℝ)| < a := by
    rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_sub, abs_lt]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  exact (not_lt_of_ge (le_mul_of_one_le_right ha.le hb)) hu

end SpontaneousStochasticity.UniformRates.Whitney
