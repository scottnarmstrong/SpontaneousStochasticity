module

public import SpontaneousStochasticity.Classical.CubeGeometry
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice
import Mathlib.Analysis.Normed.Module.Convex

/-! # Inward rounding on the translated grid of Appendix B -/

public section

namespace SpontaneousStochasticity.Gridholder

open Homogenization Set
open SpontaneousStochasticity.Classical
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

variable {d : ℕ}

private theorem gridholder_side_mono {a b : ℤ} (hab : a ≤ b) :
    (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num) hab

/-- Both choices of target region lie in the closed outer cube. -/
theorem gridholder_region_subset {m : ℤ} {y : Vec d} {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m))) :
    V ⊆ closure (openCube y (3 ^ m)) := by
  rcases hV with rfl | rfl
  · rw [openCube_eq_supBall y (by positivity), closure_openCube_eq_supClosedBall y (by positivity)]
    intro x hx
    exact (Metric.mem_ball.mp hx).le.trans
      (div_le_div_of_nonneg_right (gridholder_side_mono (by omega)) (by norm_num))
  · exact Subset.rfl

private theorem gridholder_lattice_misses_face {n m : ℤ} (hnm : n ≤ m) (a : ℤ) :
    |(3 : ℝ) ^ n * (a : ℝ)| ≠ (3 : ℝ) ^ m / 2 := by
  let k := (m - n).toNat
  have hk : (k : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
  have he : (3 : ℝ) ^ m = (3 : ℝ) ^ n * (3 : ℝ) ^ k := by
    rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  intro h
  have hs : 0 < (3 : ℝ) ^ n := by positivity
  rw [abs_mul, abs_of_pos hs, he, mul_div_assoc] at h
  have h' := mul_left_cancel₀ hs.ne' h
  have hZ : (2 : ℤ) * |a| = (3 : ℤ) ^ k := by
    exact_mod_cast (show (2 : ℝ) * |(a : ℝ)| = (3 : ℝ) ^ k by linarith only [h'])
  have ho : Odd ((3 : ℤ) ^ k) := (show Odd (3 : ℤ) from ⟨1, by norm_num⟩).pow
  obtain ⟨b, hb⟩ := ho
  omega

/-- Round toward the common center on mesh `3 ^ n`, retaining both region memberships
and nesting the clipped cube at the next scale. This also applies to a center on a face. -/
theorem gridholder_round {m n ℓ : ℤ} {y x : Vec d} {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m)))
    (hx : x ∈ V) (hn : n ≤ ℓ) (hℓ : ℓ ≤ m - 1) :
    ∃ z ∈ triadicLatticeAt y (3 ^ n), z ∈ V ∧ z ∈ openCube y (3 ^ m) ∧
      dist x z < (3 : ℝ) ^ n ∧
      truncatedOpenCube y x (3 ^ m) (3 ^ ℓ) ⊆
        truncatedOpenCube y z (3 ^ m) (3 ^ (ℓ + 1)) := by
  have hs : 0 < (3 : ℝ) ^ n := by positivity
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  let z := triadicGridPointAt y ((3 : ℝ) ^ n) x
  have hzG : z ∈ triadicLatticeAt y ((3 : ℝ) ^ n) :=
    triadicGridPointAt_mem_triadicLatticeAt _ _ _
  have hxQ := gridholder_region_subset hV hx
  rw [closure_openCube_eq_supClosedBall y hm, Metric.mem_closedBall] at hxQ
  have hzy : dist z y ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : z - y = triadicGridPoint ((3 : ℝ) ^ n) (x - y) := add_sub_cancel_left y _
    rw [he]
    exact norm_triadicGridPoint_le hs _
  have hzQ : z ∈ openCube y (3 ^ m) := by
    rw [openCube_eq_supBall y hm, Metric.mem_ball, dist_pi_lt_iff (half_pos hm)]
    intro i
    have hi := (dist_pi_le_iff (half_pos hm).le).1 (hzy.trans hxQ) i
    obtain ⟨a, ha⟩ := hzG i
    rw [Real.dist_eq]
    rw [Real.dist_eq] at hi
    change z i - y i = (3 : ℝ) ^ n * (a : ℝ) at ha
    rw [ha] at hi ⊢
    exact hi.lt_of_ne (gridholder_lattice_misses_face (by omega : n ≤ m) a)
  have hzV : z ∈ V := by
    rcases hV with rfl | rfl
    · rw [openCube_eq_supBall y (by positivity)] at hx ⊢
      exact triadicGridPointAt_mem_ball hs hx
    · exact subset_closure hzQ
  have hdist : dist x z < (3 : ℝ) ^ n := by
    rw [dist_eq_norm]
    exact norm_sub_triadicGridPointAt_lt hs y x
  refine ⟨z, hzG, hzV, hzQ, hdist, ?_⟩
  intro w hw
  refine ⟨?_, hw.2⟩
  have hwx := hw.1
  rw [openCube_eq_supBall x (by positivity), Metric.mem_ball] at hwx
  rw [openCube_eq_supBall z (by positivity), Metric.mem_ball, zpow_add₀ (by norm_num),
    zpow_one]
  have hxz := hdist.trans_le (gridholder_side_mono hn)
  linarith only [dist_triangle w x z, hwx, hxz]

/-- Convexity and the sup-metric diameter used in the six-piece argument. -/
theorem gridholder_region_geometry {m : ℤ} {y : Vec d} {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m))) :
    Convex ℝ V ∧ ∀ x ∈ V, ∀ z ∈ V, dist x z ≤ (3 : ℝ) ^ m := by
  constructor
  · rcases hV with rfl | rfl
    · rw [openCube_eq_supBall y (by positivity)]
      exact convex_ball _ _
    · rw [closure_openCube_eq_supClosedBall y (by positivity)]
      exact convex_closedBall _ _
  · intro x hx z hz
    have hsub := gridholder_region_subset hV
    have h := closure_openCube_eq_supClosedBall y (r := (3 : ℝ) ^ m) (by positivity)
    have hx' := Metric.mem_closedBall.mp (h ▸ hsub hx)
    have hz' := Metric.mem_closedBall.mp (h ▸ hsub hz)
    rw [dist_comm z y] at hz'
    linarith only [dist_triangle x y z, hx', hz']

end SpontaneousStochasticity.Gridholder
