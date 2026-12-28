module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TestFunction

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The Sobolev pairing of the localized gradient with the transposed stream times a test, the
two Bessel potentials of opposite orders (a copy of `Interfaces.Domain.hasDomainFluxPairing`). -/
noncomputable def domainFluxPairing {d : ℕ} (theta : ℝ)
    (kappa : Vec d → Mat d) (u zeta : Vec d → ℝ)
    (psi : EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (value : ℂ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  let L2 := Lp ℂ 2 (volume : Measure E)
  ∃ (w : L2) (D b B : Fin d → L2),
    (∀ᵐ x ∂(volume : Measure E), w x =
      Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    (∀ i,
      besselPotential E ℂ (-theta)
        (LineDeriv.lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistribution w)) =
          Lp.toTemperedDistribution (D i) ∧
      (∀ᵐ x ∂(volume : Measure E), b i x =
        ∑ k, Complex.ofReal (kappa (WithLp.ofLp x) k i) * psi x k) ∧
      besselPotential E ℂ theta (Lp.toTemperedDistribution (b i)) = Lp.toTemperedDistribution (B i)) ∧
    value = ∑ i, inner ℂ (D i) (B i)

end SpontaneousStochasticity.Yaglom
