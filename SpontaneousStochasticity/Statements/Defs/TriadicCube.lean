module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- The open cube of side length `3^M` centred at the origin. -/
@[expose] noncomputable def triadicCube (d : ℕ) (M : ℕ+) : Opens (Vec d) :=
  ⟨openCube 0 ((3 : ℝ) ^ (M : ℕ)), by
    exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)⟩

end SpontaneousStochasticity
