module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open scoped NNReal

/-- Observation time whose inviscid spreading length equals `A * ell`. -/
@[expose] noncomputable def halfEnergyTime (gamma cstar A ell : {r : ℝ // 0 < r}) : ℝ≥0 :=
  ⟨Real.sqrt (gamma.1 / cstar.1) * Real.rpow (A.1 * ell.1) (2 - gamma.1),
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_nonneg A.2.le ell.2.le) _)⟩

end SpontaneousStochasticity
