module

import SpontaneousStochasticity.Proofs.Yaglom.IsCurrentPairUnique
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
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

/-- The value of the current on a test supported in a compact set does not depend on the Sobolev order or on the cutoff used
to compute it. -/
theorem isCurrentPair_unique {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ) (k : Vec d → Mat d)
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (K : Set (Vec d)) (_hK : IsCompact K)
    (psi : Vec d → Vec d) (a a' : ℝ) :
    IsCurrentPair gamma k u K psi a → IsCurrentPair gamma k u K psi a' → a = a' :=
  by exact SpontaneousStochasticity.Proofs.isCurrentPair_unique gamma k u K _hK psi a a'

end SpontaneousStochasticity.Yaglom
