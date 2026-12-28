module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowGrad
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

/-- The window dissipation 𝒟(θ;χ) = −∫ χθ Lθ − ⟨J,θ∇χ⟩,
with the spatial product integrable and the current pairing defined. -/
noncomputable def IsLocalDissipation {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (chi : 𝓓(G, ℝ)) (D : ℝ) : Prop :=
  IntegrableOn (fun x => chi x * u x * v x) (G : Set (Vec d)) ∧
  ∃ a : ℝ, IsCurrentPair gamma k u (tsupport (⇑chi)) (windowGrad chi (⇑u)) a ∧
    D = -(∫ x in (G : Set (Vec d)), chi x * u x * v x) - a

end SpontaneousStochasticity.Yaglom
