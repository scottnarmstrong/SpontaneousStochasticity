module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Separation of nested cubes -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization Set
open SpontaneousStochasticity.Classical (openCube_eq_supBall)

noncomputable section

variable {d : ℕ}

/-- A small displacement from a point in the inner cube remains in the outer cube. -/
theorem cube_add_mem_of_gap (z x y : Vec d) (a b R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hgap : a/2 + R ≤ b/2)
    (hx : x ∈ openCube z a) (hy : ‖y‖ < R) :
    x+y ∈ openCube z b := by
  rw [openCube_eq_supBall z ha, Metric.mem_ball, dist_eq_norm] at hx
  rw [openCube_eq_supBall z hb, Metric.mem_ball, dist_eq_norm]
  have H : x+y-z = (x-z)+y := by abel
  rw [H]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A sufficiently small displacement from outside the larger cube stays outside the smaller cube. -/
theorem cube_add_notMem_of_gap (z x y : Vec d) (a b R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hgap : a/2 + R ≤ b/2)
    (hx : x ∉ openCube z b) (hy : ‖y‖ < R) :
    x+y ∉ openCube z a := by
  intro H
  apply hx
  have H' := cube_add_mem_of_gap z (x+y) (-y) a b R ha hb hgap H
    (by simpa using hy)
  simpa using H'

/-- The derivative agrees on an open set where two functions agree. -/
theorem fderiv_eq_of_eqOn_open {f g : Vec d → ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfg : EqOn f g U) {x : Vec d} (hx : x ∈ U) :
    fderiv ℝ f x = fderiv ℝ g x :=
  (hfg.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq

/-- All iterated derivatives vanish outside the topological support. -/
theorem iteratedFDeriv_eq_zero_of_notMem_tsupport (f : Vec d → ℝ) (n : ℕ)
    (x : Vec d) (hx : x ∉ tsupport f) : iteratedFDeriv ℝ n f x = 0 := by
  have h : x ∉ tsupport (iteratedFDeriv ℝ n f) := fun H =>
    hx (tsupport_iteratedFDeriv_subset n H)
  exact image_eq_zero_of_notMem_tsupport h

end
end SpontaneousStochasticity.Sharp.Heat
