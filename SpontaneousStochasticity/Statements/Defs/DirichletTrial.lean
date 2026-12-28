module

public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import Homogenization.Sobolev.H1.Definitions

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- A trial with zero trace on the potential and square-integrable current and divergence. -/
@[expose] def DirichletTrial {d : ℕ} (Q : Opens (Vec d)) : Type :=
  H10Function (Q : Set (Vec d)) × CurrentWithDivergence Q

end SpontaneousStochasticity
