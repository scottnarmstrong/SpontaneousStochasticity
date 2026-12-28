module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SmoothFlux
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Approximates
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

/-- The common flux limit Y^ν(r) of the smooth resolvent fluxes for every locally uniform
smooth approximation of k̃, with at least one such approximation. -/
noncomputable def IsFluxLimit {d : ℕ} (k : Vec d → Mat d) (nu lam : PosReal) (f : WholeL2 d)
    (r : PosReal) (Y : ℝ) : Prop :=
  (∃ h : ℕ → SmoothStream d, Approximates h k) ∧
  ∀ h : ℕ → SmoothStream d, Approximates h k →
    ∃ w : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (w n)) ∧
      Tendsto (fun n => smoothFlux (h n) (w n).1 r) atTop (𝓝 Y)

end SpontaneousStochasticity.Yaglom
