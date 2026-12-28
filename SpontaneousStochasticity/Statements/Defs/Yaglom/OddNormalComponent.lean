module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.UnitSphere
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SepBall
public import Homogenization.Ambient.Basic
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

/-- The longitudinal flux −2(F(re) − F(−re)) · e in direction e. -/
noncomputable def oddNormalComponent {d : ℕ} {r r0 : PosReal} (hr : r.1 < r0.1)
    (F : SepBall d r0 → EVec d) (e : UnitSphere d) : ℝ :=
  -2 * vecDot (WithLp.ofLp (F ⟨r.1 • e.1, by
      have he : ‖e.1‖ = 1 := by simp
      simpa [SepBall, norm_smul, abs_of_pos r.2, he] using hr⟩ -
    F ⟨-(r.1 • e.1), by
      have he : ‖e.1‖ = 1 := by simp
      simpa [SepBall, norm_smul, abs_of_pos r.2, he] using hr⟩)) (WithLp.ofLp e.1)

end SpontaneousStochasticity.Yaglom
