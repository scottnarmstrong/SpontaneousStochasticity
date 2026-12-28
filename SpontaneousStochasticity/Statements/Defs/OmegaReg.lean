module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The regularity event of the shell model -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02

/-- The paper's regularity event. The third term uses the Lipschitz seminorm
of the first derivative, in the Euclidean induced norms of the first two terms. -/
@[expose] noncomputable def OmegaReg (d : ℕ) (gamma : ℝ) : Set (ShellSequence d) :=
  {j | ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ) (n : ℤ),
    let B : Set (Vec d) := {x | vecNorm x < (2 : ℝ) ^ k}
    let valueSize := ⨆ x : B, matrixOperatorNorm (j n x.1)
    let derivSize := ⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)
    let derivLip := sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
        vecNorm (x.1 - y.1)})
    Real.rpow 3 (-gamma * (n : ℝ)) *
      (valueSize + (3 : ℝ) ^ n * derivSize + (3 : ℝ) ^ (2 * n) * derivLip) ≤
        A * Real.sqrt (1 + (k : ℝ) + (n.natAbs : ℝ))}

end SpontaneousStochasticity
