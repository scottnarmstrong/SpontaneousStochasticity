module

public import SpontaneousStochasticity.Holderlocal.TileDepth
import Homogenization.Geometry.TriadicPartition
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The nine intervals in each coordinate of the tiled cube -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization Set

private def gridHighDigit (n : Fin 9) : Fin 3 := ⟨n.1 / 3, by omega⟩
private def gridLowDigit (n : Fin 9) : Fin 3 := ⟨n.1 % 3, by omega⟩

/-- The depth-two tile with the indicated coordinate indices, from left to right. -/
def holderGridTile {d : ℕ} (m : ℤ) (i : Fin d → Fin 9) : HolderTiles d m := by
  let W : TriadicCube d := ⟨m, fun j => (gridHighDigit (i j) : ℤ) - 1⟩
  let Q : TriadicCube d := ⟨m - 1, fun j => (i j : ℤ) - 4⟩
  refine ⟨Q, mem_descendantsAtDepth_succ_iff.mpr ⟨W, ?_, ?_⟩⟩
  · apply mem_descendantsAtDepth_succ_iff.mpr
    refine ⟨originCube d (m + 1), by simp [descendantsAtDepth], ?_⟩
    refine Finset.mem_image.mpr ⟨fun j => gridHighDigit (i j), Finset.mem_univ _, ?_⟩
    congr 1
    · change m + 1 - 1 = m
      omega
    · funext j
      change 3 * (0 : ℤ) + (gridHighDigit (i j) : ℤ) - 1 = _
      simp
  · refine Finset.mem_image.mpr ⟨fun j => gridLowDigit (i j), Finset.mem_univ _, ?_⟩
    congr 1
    funext j
    change 3 * ((gridHighDigit (i j) : ℤ) - 1) + (gridLowDigit (i j) : ℤ) - 1 =
      (i j : ℤ) - 4
    dsimp [gridHighDigit, gridLowDigit]
    omega

/-- The coordinates of the tile center in units of its side length. -/
theorem holderGridTile_center {d : ℕ} (m : ℤ) (z : Vec d) (i : Fin d → Fin 9)
    (j : Fin d) :
    holderTileCenter z (holderGridTile m i) j =
      z j + ((i j : ℝ) - 4) * (3 : ℝ) ^ (m - 1) := by
  change z j + (((i j : ℤ) - 4 : ℤ) : ℝ) * (3 : ℝ) ^ (m - 1) = _
  push_cast
  rfl

/-- A point in a closed tile is exactly a point between the two grid
endpoints in every coordinate. -/
theorem mem_closure_holderGridTile_iff {d : ℕ} (m : ℤ) (z : Vec d)
    (i : Fin d → Fin 9) (x : Vec d) :
    x ∈ closure (openCube (holderTileCenter z (holderGridTile m i)) ((3 : ℝ) ^ (m - 1))) ↔
      ∀ j, z j + ((i j : ℝ) - 9 / 2) * (3 : ℝ) ^ (m - 1) ≤ x j ∧
        x j ≤ z j + ((i j : ℝ) - 7 / 2) * (3 : ℝ) ^ (m - 1) := by
  let r : ℝ := (3 : ℝ) ^ (m - 1)
  have hr : 0 < r := by dsimp [r]; positivity
  rw [Classical.closure_openCube_eq_supClosedBall _ hr, Metric.mem_closedBall,
    dist_pi_le_iff (half_pos hr).le]
  simp only [Real.dist_eq, abs_le, holderGridTile_center]
  constructor <;> intro hx j <;> specialize hx j <;>
    rcases hx with ⟨h₁, h₂⟩ <;> constructor <;> dsimp only [r] at * <;>
    linarith only [h₁, h₂]

/-- The inner cube has side nine times the tile side. -/
theorem holderGrid_side (m : ℤ) :
    (3 : ℝ) ^ (m + 1) = 9 * (3 : ℝ) ^ (m - 1) := by
  rw [show m + 1 = 2 + (m - 1) by omega, zpow_add₀ (by norm_num)]
  norm_num

/-- Each point in the inner cube is in the closure of a grid tile. -/
theorem exists_mem_closure_holderGridTile {d : ℕ} (m : ℤ) (z : Vec d) {x : Vec d}
    (hx : x ∈ openCube z ((3 : ℝ) ^ (m + 1))) :
    ∃ i : Fin d → Fin 9,
      x ∈ closure (openCube (holderTileCenter z (holderGridTile m i)) ((3 : ℝ) ^ (m - 1))) := by
  let r : ℝ := (3 : ℝ) ^ (m - 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let t (j : Fin d) : ℝ := (x j - z j) / r + 9 / 2
  have ht (j : Fin d) : 0 < t j ∧ t j < 9 := by
    have hh := hx j (Set.mem_univ _)
    change z j - (3 : ℝ) ^ (m + 1) / 2 < x j ∧ x j < z j + (3 : ℝ) ^ (m + 1) / 2 at hh
    rw [holderGrid_side] at hh
    change z j - 9 * r / 2 < x j ∧ x j < z j + 9 * r / 2 at hh
    dsimp [t]
    have hlo : -(9 / 2 : ℝ) < (x j - z j) / r := (lt_div_iff₀ hr).2 (by linarith only [hh.1])
    have hhi : (x j - z j) / r < 9 / 2 := (div_lt_iff₀ hr).2 (by linarith only [hh.2])
    constructor <;> linarith only [hlo, hhi]
  let i (j : Fin d) : Fin 9 := ⟨(⌊t j⌋).toNat, by
    have hb : ⌊t j⌋ < 9 := Int.floor_lt.mpr (by exact_mod_cast (ht j).2)
    omega⟩
  refine ⟨i, (mem_closure_holderGridTile_iff m z i x).2 fun j => ?_⟩
  have hlo : (i j : ℝ) ≤ t j := by
    have hn : 0 ≤ ⌊t j⌋ := Int.floor_nonneg.mpr (ht j).1.le
    change (((⌊t j⌋).toNat : ℕ) : ℝ) ≤ _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact Int.floor_le _
  have hhi : t j < (i j : ℝ) + 1 := by
    have hn : 0 ≤ ⌊t j⌋ := Int.floor_nonneg.mpr (ht j).1.le
    change _ < (((⌊t j⌋).toNat : ℕ) : ℝ) + 1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact Int.lt_floor_add_one _
  change z j + ((i j : ℝ) - 9 / 2) * r ≤ x j ∧ x j ≤ z j + ((i j : ℝ) - 7 / 2) * r
  have hm := div_mul_cancel₀ (x j - z j) hr.ne'
  have hl := mul_le_mul_of_nonneg_right hlo hr.le
  have hh := mul_le_mul_of_nonneg_right hhi.le hr.le
  dsimp only [t] at hl hh
  constructor <;> nlinarith only [hm, hl, hh]

end SpontaneousStochasticity.Holderlocal
