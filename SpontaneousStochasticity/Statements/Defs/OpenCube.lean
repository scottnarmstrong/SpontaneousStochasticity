module

public import Homogenization.Ambient.Basic
public import Mathlib.Topology.Order.Basic

/-! # Open cubes for the killed equations -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

/-- The axis-parallel open cube of side length `r` with center `z`. -/
@[expose] def openCube {d : ℕ} (z : Homogenization.Vec d) (r : ℝ) :
    Set (Homogenization.Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (z i - r / 2) (z i + r / 2)

end SpontaneousStochasticity
