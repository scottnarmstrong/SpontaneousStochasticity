module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.SeparationOpen
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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

/-- The identity ∇ᵧ·F = g on Bᵣ₀, expressed by integration by parts
against every compactly supported smooth scalar test. -/
noncomputable def HasWeakDivergence {d : ℕ} {r0 : PosReal} (F : SepBall d r0 → EVec d)
    (g : SepBall d r0 → ℝ) : Prop :=
  let mu := (volume : Measure (EVec d)).comap (Subtype.val : SepBall d r0 → EVec d)
  ∀ psi : 𝓓(separationOpen d r0, ℝ),
    let a := fun y : SepBall d r0 => g y * psi y.1
    let b := fun y : SepBall d r0 => fderiv ℝ (⇑psi) y.1 (F y)
    Integrable a mu ∧ Integrable b mu ∧ (∫ y, a y ∂mu) = -(∫ y, b y ∂mu)

end SpontaneousStochasticity.Yaglom
