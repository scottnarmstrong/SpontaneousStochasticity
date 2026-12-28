module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.StructureFunction
public import SpontaneousStochasticity.Statements.Defs.Yaglom.BalanceRhs
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.TestFunction

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The two-point identity for Y^ν(r)/r, including the radial derivative of the direction-averaged
squared increment and integrability of the terms. -/
noncomputable def IsBalance {d : ℕ} (nu lam : PosReal) (f : WholeL2 d) (w : H1Pair d)
    (r : PosReal) (Y : ℝ) : Prop :=
  (∀ e : UnitSphere d, Integrable (fun x => (increment (⇑w.1) (r.1 • e.1) x)^2) ∧
    Integrable (fun x => increment (⇑w.1) (r.1 • e.1) x *
      vecDot (WithLp.ofLp e.1) (WithLp.ofLp (w.2 (x + WithLp.ofLp (r.1 • e.1)))))) ∧
  Integrable (fun e : UnitSphere d => ∫ x, (increment (⇑w.1) (r.1 • e.1) x)^2) (directionMeasure d) ∧
  Integrable (radialDensity w r) (directionMeasure d) ∧
  (∀ y : EVec d, Integrable (fun x => increment (⇑w.1) y x * increment (⇑(f - lam.1 • w.1)) y x)) ∧
  IntegrableOn (sourceDensity w.1 f lam) (Metric.ball 0 r.1) ∧
  HasDerivAt (structureFunction w.1) (sphereMean (radialDensity w r)) r.1 ∧
  Y / r.1 = balanceRhs nu lam f w r

end SpontaneousStochasticity.Yaglom
