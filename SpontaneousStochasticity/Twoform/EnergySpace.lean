module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The Sobolev domain of a triadic cube -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization Resolvent

/-- Each triadic cube is an open bounded convex domain. -/
theorem twoform_triadic_domain {d : ℕ} (M : ℕ+) :
    IsOpenBoundedConvexDomain (triadicCube d M : Set (Vec d)) :=
  killed_openCube_domain 0 ((3 : ℝ) ^ M.val)

end SpontaneousStochasticity.Twoform
