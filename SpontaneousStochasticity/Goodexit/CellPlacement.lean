module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section5.Trace.HitExitBridge
public import Algsuperdiff.Section5.Support.PercolationScale
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Placement of normalized lattice cells

Lengths in the lattice argument are measured in units of three to the
power one below the scale of the good cube.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization Set SpontaneousStochasticity.Classical
open Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Trace Algsuperdiff.Section5.Support

variable {d : ℕ}

private theorem affine_dist (s : ℝ) (hs : 0 < s) (z x y : Vec d) :
    dist (z + s • x) (z + s • y) = s * dist x y := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, ← dist_eq_norm]

/-- The spatial homeomorphism that places the normalized lattice at the
scale of a cube and translates the annulus to its center. -/
@[expose] noncomputable def exitCellPlacement (z : Vec d) (n : ℤ) : Vec d ≃ₜ Vec d :=
  (Homeomorph.smulOfNeZero ((3 : ℝ) ^ (n - 1)) (zpow_ne_zero _ (by norm_num))).trans
    (Homeomorph.addLeft z)

/-- The placement is affine with lattice spacing three to the power n minus one. -/
theorem exitCellPlacement_apply (z : Vec d) (n : ℤ) (x : Vec d) :
    exitCellPlacement z n x = z + (3 : ℝ) ^ (n - 1) • x := rfl

private theorem placed_ball (z : Vec d) (n : ℤ) (y : Vec d) (r : ℝ) :
    exitCellPlacement z n '' Metric.ball y r =
      Metric.ball (exitCellPlacement z n y) (((3 : ℝ) ^ (n - 1)) * r) := by
  let e := exitCellPlacement z n
  let s := (3 : ℝ) ^ (n - 1)
  have hs : 0 < s := by dsimp only [s]; positivity
  have he (x : Vec d) : dist (e x) (e y) = s * dist x y := affine_dist s hs z x y
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Metric.mem_ball.2 ((he v).trans_lt (mul_lt_mul_of_pos_left (Metric.mem_ball.1 hv) hs))
  · intro hx
    refine ⟨e.symm x, Metric.mem_ball.2 ?_, e.apply_symm_apply x⟩
    have hh := Metric.mem_ball.1 hx
    change dist x (e y) < s * r at hh
    have hdist := he (e.symm x)
    rw [e.apply_symm_apply] at hdist
    exact lt_of_mul_lt_mul_left (hdist.symm.trans_lt hh) hs.le

private theorem placed_site (z : Vec d) (n : ℤ) (v : Site d) :
    exitCellPlacement z n (rescaleSite 0 v) = z + rescaledLatticePoint n v := by
  ext i
  simp only [exitCellPlacement_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    rescaleSite, rescaledLatticePoint, zpow_zero, mul_one]
  have he : (3 : ℝ) ^ (n - 1) = Real.rpow 3 ((n : ℝ) - 1) := by
    calc
      (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ (((n - 1 : ℤ) : ℝ)) := (Real.rpow_intCast _ _).symm
      _ = _ := by rw [Int.cast_sub, Int.cast_one]; rfl
  rw [he]

/-- Normalized cells and their open enlargements become the closed middle
third and the physical cube at the chosen lattice site. -/
theorem exit_placed_cells (z : Vec d) (n : ℤ) (v : Site d) :
    exitCellPlacement z n '' closedPartitionCube 0 v =
      closure (openCube (z + rescaledLatticePoint n v) ((3 : ℝ) ^ (n - 1))) ∧
    exitCellPlacement z n '' openEnlargedPartitionCube 0 v =
      openCube (z + rescaledLatticePoint n v) ((3 : ℝ) ^ n) := by
  have hpos : 0 < (3 : ℝ) ^ (n - 1) := by positivity
  constructor
  · rw [closure_openCube_eq_supClosedBall _ hpos]
    unfold closedPartitionCube
    rw [zpow_zero, mul_one, ← closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
      (exitCellPlacement z n).image_closure, placed_ball, placed_site,
      closure_ball _ (mul_ne_zero hpos.ne' (by norm_num))]
    congr 1
    ring
  · unfold openEnlargedPartitionCube
    rw [zpow_zero, mul_one, placed_ball, placed_site, openCube_eq_supBall _ (by positivity)]
    congr 1
    have hn : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1) * 3 := by
      calc
        (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
        _ = _ := by rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    rw [hn]
    ring

/-- At separation k, the balls used by the chain are precisely the two
physical annulus cubes. -/
theorem exit_placed_annulus (z : Vec d) (n : ℤ) (k : ℕ) :
    exitCellPlacement z n '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ k / 2) =
      openCube z ((3 : ℝ) ^ (n + (k : ℤ) - 1)) ∧
    exitCellPlacement z n '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2) =
      openCube z ((3 : ℝ) ^ (n + (k : ℤ))) := by
  have h (k : ℕ) :
      exitCellPlacement z n '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ k / 2) =
        openCube z ((3 : ℝ) ^ (n + (k : ℤ) - 1)) := by
    rw [placed_ball, exitCellPlacement_apply, smul_zero, add_zero, openCube_eq_supBall _ (by positivity)]
    congr 1
    rw [show n + (k : ℤ) - 1 = (n - 1) + (k : ℤ) by omega,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    ring
  refine ⟨h k, ?_⟩
  have he : n + ((k + 1 : ℕ) : ℤ) - 1 = n + (k : ℤ) := by omega
  simpa only [he] using h (k + 1)

end SpontaneousStochasticity.Goodexit
