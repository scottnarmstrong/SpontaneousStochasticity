module

public import SpontaneousStochasticity.Statements.Defs.IsL2PathOrbit

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory
open scoped NNReal Topology

/-- The graph of the strong (L^2) generator, with zero extension for the
killed transitions and a strong right difference quotient at zero. -/
@[expose] noncomputable def HasPathGeneratorValue {d : ℕ} (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) : Prop :=
  ∃ orbit, IsL2PathOrbit L G u orbit ∧
    Tendsto (fun t : ℝ≥0 => ((t : ℝ)⁻¹) • (orbit t - u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 v)

end SpontaneousStochasticity
