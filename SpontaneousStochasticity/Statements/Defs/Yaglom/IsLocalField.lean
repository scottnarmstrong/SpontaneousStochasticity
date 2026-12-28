module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowGrad
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The pointwise formulas for F_χ(y) = ⟨J,χ δᵧθ⟩ and its divergence value g(y),
using the translated scalar in the window-gradient term and in the pairing with Lθ. -/
noncomputable def IsLocalField {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (chi : 𝓓(G, ℝ)) (r0 : PosReal) (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ) : Prop :=
  ∀ y : SepBall d r0,
    let translate := fun x : Vec d => u (x + WithLp.ofLp y.1)
    (∀ i, IsCurrentPair gamma k u (tsupport (⇑chi))
      (fun x j => if j = i then chi x * increment (⇑u) y.1 x else 0) (F y i)) ∧
    IntegrableOn (fun x => chi x * translate x * v x) (G : Set (Vec d)) ∧
    ∃ a : ℝ, IsCurrentPair gamma k u (tsupport (⇑chi)) (windowGrad chi translate) a ∧
      g y = -(∫ x in (G : Set (Vec d)), chi x * translate x * v x) - a

end SpontaneousStochasticity.Yaglom
