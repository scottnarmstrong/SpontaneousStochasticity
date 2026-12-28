module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SmoothStream
public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.TestFunction
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The weak equation λθ − ∇·((νI − h)∇θ) = f for a smooth stream h,
with the L² weak gradient of θ recorded alongside θ. -/
noncomputable def IsSmoothResolvent {d : ℕ} (h : SmoothStream d) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) : Prop :=
  HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)) ∧
  ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
    lam.1 * (∫ x, w.1 x * phi x) +
      (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) - h.1 x) (WithLp.ofLp (w.2 x)))
        (fun i => fderiv ℝ (⇑phi) x (basisVec i))) = ∫ x, f x * phi x

end SpontaneousStochasticity.Yaglom
