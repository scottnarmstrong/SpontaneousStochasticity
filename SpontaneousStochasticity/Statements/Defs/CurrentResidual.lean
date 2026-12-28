module

public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Homogenization.Sobolev.H1.Definitions

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization TopologicalSpace

/-- The residual `j - k̃ ∇v` appearing in the trial energy. -/
@[expose] noncomputable def currentResidual {d : ℕ} {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {Q : Opens (Vec d)} (v : H1Function (Q : Set (Vec d)))
    (current : CurrentWithDivergence Q) (x : Vec d) : EuclideanSpace ℝ (Fin d) :=
  current.1.1 x - WithLp.toLp 2 (matVecMul (anchoredStream hgamma j x) (v.grad x))

end SpontaneousStochasticity
