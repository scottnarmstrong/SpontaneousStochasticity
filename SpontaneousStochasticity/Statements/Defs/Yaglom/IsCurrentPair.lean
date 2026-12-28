module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.DomainFluxPairing
public import Mathlib.Analysis.Distribution.TestFunction
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- The real Sobolev pairing ⟨J,ψ⟩ for a test supported in K, computed with a cutoff
equal to one near K and an order between γ/2 and γ. -/
noncomputable def IsCurrentPair {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ)
    (k : Vec d → Mat d) (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (K : Set (Vec d)) (psi : Vec d → Vec d) (a : ℝ) : Prop :=
  ∃ (q : ℝ) (zeta : 𝓓(G, ℝ)), gamma / 2 < q ∧ q < gamma ∧
    K ⊆ interior {x | zeta x = 1} ∧ (∀ x ∉ K, psi x = 0) ∧
    ∃ b : ℂ, domainFluxPairing q k (⇑u) (⇑zeta)
      (fun x i => Complex.ofReal (psi (WithLp.ofLp x) i)) b ∧ b.re = a

end SpontaneousStochasticity.Yaglom
