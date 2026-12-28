module

public import SpontaneousStochasticity.Statements.Defs.PathTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- The (L^2(G)) orbit of a datum under the path transitions, using zero extension
on the spatial side and integrable expectations at a.e. starting point. -/
@[expose] noncomputable def IsL2PathOrbit {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (orbit : ℝ≥0 → Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) : Prop :=
  let U : Set (Vec d) := G
  ∀ t, ∀ᵐ x ∂volume.restrict U,
    ∃ hf : Integrable (fun w : ContinuousPath (Vec d) => U.indicator (⇑f) (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}),
      orbit t x = pathTransition L G t (U.indicator (⇑f)) x hf

end SpontaneousStochasticity
