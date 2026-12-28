module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.UnitSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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

/-- Surface measure σ on ∂B₁ divided by its total mass. -/
noncomputable def directionMeasure (d : ℕ) : Measure (UnitSphere d) :=
  ((volume : Measure (EVec d)).toSphere Set.univ)⁻¹ • (volume : Measure (EVec d)).toSphere

end SpontaneousStochasticity.Yaglom
