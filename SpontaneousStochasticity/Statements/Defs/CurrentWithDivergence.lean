module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.Distribution

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- A square-integrable current paired with its negative distributional divergence. -/
@[expose] def CurrentWithDivergence {d : ℕ} (Q : Opens (Vec d)) : Type :=
  {p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Q : Set (Vec d))) ×
      Lp ℝ 2 (volume.restrict (Q : Set (Vec d))) //
    ∀ phi : 𝓓(Q, ℝ),
      (∫ x in (Q : Set (Vec d)),
        ∑ i : Fin d, p.1 x i * fderiv ℝ (⇑phi) x (basisVec i)) =
      ∫ x in (Q : Set (Vec d)), p.2 x * phi x}

end SpontaneousStochasticity
