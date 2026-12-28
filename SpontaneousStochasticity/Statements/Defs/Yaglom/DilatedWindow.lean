module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import Homogenization.Ambient.Basic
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

/-- The window χ_R(x) = χ(x/R) at scale R. -/
noncomputable def dilatedWindow {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (R : PosReal) : 𝓓((⊤ : Opens (Vec d)), ℝ) := by
  let H : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero R.1⁻¹ (inv_ne_zero R.2.ne')
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => R.1⁻¹ • x) := contDiff_const_smul _
  exact ⟨fun x => chi (R.1⁻¹ • x), chi.contDiff.comp hs,
    chi.hasCompactSupport.comp_homeomorph H, Set.subset_univ _⟩

end SpontaneousStochasticity.Yaglom
