module

public import SpontaneousStochasticity.Grad.StationaryExistence

/-! # Full stationary gradients in sample L² -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The full stationary gradient, including its constant slope, in sample L². -/
@[expose] noncomputable def stationaryFullGradient (P : ProbabilityMeasure (ShellSequence d))
    (e : Vec d) (F : ShellGradientL2 P) : ShellGradientL2 P :=
  Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F

theorem ae_stationaryFullGradient_apply (e : Vec d) (F : ShellGradientL2 P) :
    stationaryFullGradient P e F =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + F ω := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 P.toMeasure (HilbertVec.ofVec e)) F,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with ω h₁ h₂
  exact h₁.trans (congrArg (· + F ω) h₂)

end SpontaneousStochasticity.Diffstat
