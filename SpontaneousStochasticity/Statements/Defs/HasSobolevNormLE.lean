module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Distribution.Sobolev

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TemperedDistribution
open scoped ENNReal

/-- The Bessel-potential norm bound for an (L^2) function in Euclidean
coordinates, including negative real orders. -/
@[expose] noncomputable def HasSobolevNormLE {d : ℕ} (s : ℝ)
    (f : Vec d → ℝ) (C : ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  ∃ (u v : Lp ℂ 2 (volume : Measure E)),
    (∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x))) ∧
    besselPotential E ℂ s (MeasureTheory.Lp.toTemperedDistribution u) =
      MeasureTheory.Lp.toTemperedDistribution v ∧
    ‖v‖ ≤ C

end SpontaneousStochasticity
