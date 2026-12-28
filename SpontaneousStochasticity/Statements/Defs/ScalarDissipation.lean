module

public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped NNReal

/-- Twice viscosity times the time-integrated squared (L^2) gradient. -/
@[expose] noncomputable def scalarDissipation {d : ℕ}
    (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (grad : ScalarGradient d) : ℝ :=
  2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖grad.1 t‖ ^ 2)

end SpontaneousStochasticity
