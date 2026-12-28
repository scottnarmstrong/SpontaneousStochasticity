module

public import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Finite localization of the translated partition on a cube -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Interfaces.Dirmean

/-- Only finitely many lattice-centered cubes of a fixed side meet a
given bounded cube. The selected indices are exactly the ones in the
localization criterion. -/
theorem localBlock_finiteMeetingCenters {d : ℕ} (z : Vec d) {R r b : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hb : 0 < b) :
    ∃ S : Finset (Fin d → ℤ), ∀ l : Fin d → ℤ,
      l ∈ S ↔
      (openCube (b • (fun i => (l i : ℝ))) r ∩ openCube z R).Nonempty := by
  classical
  let M := ⌈(‖z‖ + R / 2 + r / 2) / b⌉₊
  let T (l : Fin d → ℤ) := (openCube (b • (fun i => (l i : ℝ))) r ∩ openCube z R).Nonempty
  refine ⟨(localBlock_parentGrid d M).filter T, fun l => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hl => ⟨?_, hl⟩⟩
  obtain ⟨x, hx, hz⟩ := hl
  let y : Vec d := b • (fun i => (l i : ℝ))
  have hxy : ‖x - y‖ < r / 2 := by
    rwa [Classical.openCube_eq_supBall _ hr, Metric.mem_ball, dist_eq_norm] at hx
  have hxz : ‖x - z‖ < R / 2 := by
    rwa [Classical.openCube_eq_supBall _ hR, Metric.mem_ball, dist_eq_norm] at hz
  have hy : ‖y‖ ≤ ‖z‖ + R / 2 + r / 2 := calc
    ‖y‖ = ‖(y - x) + ((x - z) + z)‖ := by rw [sub_add_cancel, sub_add_cancel]
    _ ≤ ‖y - x‖ + (‖x - z‖ + ‖z‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_sub_rev]
      linarith only [hxy, hxz]
  rw [localBlock_parentGrid, Finset.mem_Icc]
  have hM : (‖z‖ + R / 2 + r / 2) / b ≤ (M : ℝ) := Nat.le_ceil _
  have hab (i : Fin d) : |(l i : ℝ)| ≤ (M : ℝ) := by
    refine ((le_div_iff₀ hb).mpr ?_).trans hM
    have hh := (norm_le_pi_norm y i).trans hy
    change |b * (l i : ℝ)| ≤ _ at hh
    rwa [abs_mul, abs_of_pos hb, mul_comm] at hh
  exact ⟨fun i => by exact_mod_cast (abs_le.mp (hab i)).1,
    fun i => by exact_mod_cast (abs_le.mp (hab i)).2⟩

/-- Restricting the translated partition to cubes that meet a given
observation cube leaves an exact partition on the observation cube. -/
theorem localBlock_finitePartition_sum {d : ℕ} (j : ℤ)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump j C ψ)
    (z : Vec d) {R : ℝ} (hR : 0 < R) :
    let b := (3 : ℝ) ^ (j - 1)
    let r := (3 : ℝ) ^ j
    let y := fun l : Fin d → ℤ => b • (fun i => (l i : ℝ))
    ∃ S : Finset (Fin d → ℤ),
      (∀ l, l ∈ S ↔ (openCube (y l) r ∩ openCube z R).Nonempty) ∧
      ∀ x ∈ openCube z R, ∑ l ∈ S, ψ (x - y l) = 1 := by
  intro b r y
  obtain ⟨S, hS⟩ := localBlock_finiteMeetingCenters z hR
    (r := r) (b := b) (by dsimp [r]; positivity) (by dsimp [b]; positivity)
  refine ⟨S, hS, fun x hx => ?_⟩
  rw [← hψ.2.2.2.2.1 x]
  symm
  apply tsum_eq_sum
  intro l hl
  by_contra hn
  have hm := hψ.2.2.1 (subset_tsupport _ hn)
  have hy : x ∈ openCube (y l) r := by
    apply Set.mem_pi.2
    intro i hi
    have hmi := Set.mem_pi.1 hm i hi
    change 0 - (2 / 3 * r) / 2 < x i - y l i ∧
      x i - y l i < 0 + (2 / 3 * r) / 2 at hmi
    change y l i - r / 2 < x i ∧ x i < y l i + r / 2
    have hr : 0 < r := by dsimp [r]; positivity
    exact ⟨by linarith only [hmi.1, hr], by linarith only [hmi.2, hr]⟩
  exact hl ((hS l).2 ⟨x, hy, hx⟩)

end SpontaneousStochasticity.LocalBlock
