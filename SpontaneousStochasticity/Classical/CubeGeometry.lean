module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Side lengths, closures, and volumes of open and truncated cubes -/

public section

open Homogenization MeasureTheory Set
open scoped ENNReal

namespace SpontaneousStochasticity.Classical

variable {d : ℕ}

/-- A cube of positive side length is a ball for the sup metric on `Vec d`. -/
theorem openCube_eq_supBall (z : Vec d) {r : ℝ} (hr : 0 < r) :
    openCube z r = Metric.ball z (r / 2) := by
  rw [ball_pi z (half_pos hr)]
  simp only [openCube, Real.ball_eq_Ioo]

/-- The closed cube uses the same center and side length. -/
theorem closure_openCube_eq_supClosedBall (z : Vec d) {r : ℝ} (hr : 0 < r) :
    closure (openCube z r) = Metric.closedBall z (r / 2) := by
  rw [openCube_eq_supBall z hr, closure_ball z (ne_of_gt (half_pos hr))]

/-- The volume of a cube, including in dimension zero. -/
theorem volume_openCube_side (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (openCube z r) = ENNReal.ofReal (r ^ d) := by
  rw [openCube_eq_supBall z hr, Real.volume_pi_ball z (half_pos hr)]
  simp [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- A cube of any smaller positive side fits inside the given cube with the designated
point in the closure of the smaller cube. -/
theorem exists_openCube_subset_with_mem_closure {y x : Vec d} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ closure (openCube y R)) :
    ∃ z, openCube z r ⊆ openCube y R ∧ x ∈ closure (openCube z r) := by
  have hR := hr.trans_le hrR
  rw [closure_openCube_eq_supClosedBall y hR, Metric.mem_closedBall,
    dist_pi_le_iff (half_pos hR).le] at hx
  let z (i : Fin d) := max (y i - (R - r) / 2) (min (x i) (y i + (R - r) / 2))
  have hzlo (i : Fin d) : y i - (R - r) / 2 ≤ z i := le_max_left ..
  have hzhi (i : Fin d) : z i ≤ y i + (R - r) / 2 :=
    max_le (by linarith only [hrR]) (min_le_right ..)
  refine ⟨z, ?_, ?_⟩
  · intro w hw i hi
    have hh := hw i hi
    exact ⟨by linarith only [hzlo i, hh.1], by linarith only [hzhi i, hh.2]⟩
  · rw [closure_openCube_eq_supClosedBall z hr, Metric.mem_closedBall,
      dist_pi_le_iff (half_pos hr).le]
    intro i
    have hxi := abs_le.mp (show |x i - y i| ≤ R / 2 from hx i)
    change |x i - z i| ≤ r / 2
    rw [abs_le]
    constructor
    · have hzx : z i ≤ x i + r / 2 :=
        max_le (by linarith only [hxi.1]) ((min_le_left ..).trans (by linarith only [hr]))
      linarith only [hzx]
    · have hxz : x i - r / 2 ≤ z i := le_max_of_le_right <|
        le_min (by linarith only [hr]) (by linarith only [hxi.2])
      linarith only [hxz]

/-- Truncation of the cube about `x` at the boundary of the cube about `y`. -/
@[expose] def truncatedOpenCube (y x : Vec d) (R r : ℝ) : Set (Vec d) :=
  openCube x r ∩ openCube y R

/-- At least one half of each coordinate interval survives truncation. -/
theorem truncatedOpenCube_volume_bounds {y x : Vec d} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ closure (openCube y R)) :
    ENNReal.ofReal ((r / 2) ^ d) ≤ volume (truncatedOpenCube y x R r) ∧
      volume (truncatedOpenCube y x R r) ≤ ENNReal.ofReal (r ^ d) := by
  obtain ⟨z, hzQ, hxz⟩ := exists_openCube_subset_with_mem_closure
    (half_pos hr) (by linarith only [hr, hrR]) hx
  have hsub : openCube z (r / 2) ⊆ truncatedOpenCube y x R r := by
    rw [closure_openCube_eq_supClosedBall z (half_pos hr)] at hxz
    intro w hw
    refine ⟨?_, hzQ hw⟩
    rw [openCube_eq_supBall z (half_pos hr), Metric.mem_ball] at hw
    rw [openCube_eq_supBall x hr, Metric.mem_ball]
    have h := dist_triangle w z x
    rw [dist_comm z x] at h
    linarith only [h, hw, Metric.mem_closedBall.mp hxz]
  exact ⟨(volume_openCube_side z (half_pos hr)).symm.le.trans (measure_mono hsub),
    (measure_mono inter_subset_left).trans (volume_openCube_side x hr).le⟩

end SpontaneousStochasticity.Classical
