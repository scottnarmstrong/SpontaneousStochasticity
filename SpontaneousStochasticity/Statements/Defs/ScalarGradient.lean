module

public import Homogenization.Ambient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory

/-- A spatial L² gradient square-integrable in time on every positive finite horizon. -/
@[expose] def ScalarGradient (d : ℕ) : Type :=
  {grad : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) //
    ∀ T : ℝ, 0 < T → MemLp grad 2 (volume.restrict (Set.Ioo 0 T))}

end SpontaneousStochasticity
