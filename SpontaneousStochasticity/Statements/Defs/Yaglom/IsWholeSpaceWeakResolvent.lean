module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Mathlib.Analysis.Distribution.TestFunction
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

/-- The whole-space weak resolvent equation λu − ∇·(νI + κ)∇u = f, κ the anchored stream of the
sample, with the gradient recorded in its L² class (a copy of
`Interfaces.Energyform.isWholeSpaceWeakResolvent`). -/
noncomputable def IsWholeSpaceWeakResolvent {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Prop :=
  HasWeakGradientOn Set.univ (⇑u.1) (fun x => WithLp.ofLp (u.2 x)) ∧
    ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
      lam * (∫ x, u.1 x * phi x) +
        (∫ x, vecDot
          (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (u.2 x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) =
        ∫ x, f x * phi x

end SpontaneousStochasticity.Yaglom
