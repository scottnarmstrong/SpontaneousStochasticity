module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
import Algsuperdiff.Frozen.Assumptions.ShellField
import MarkovProcess.Path.Basic
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of `SpontaneousStochasticity.Yaglom.isCurrentPair_unique`: the value of the current on a compactly supported test
does not depend on the Sobolev order or on the cutoff. -/

public section

namespace SpontaneousStochasticity.Proofs

open Homogenization MeasureTheory TopologicalSpace

theorem isCurrentPair_unique {d : ℕ} {G : Opens (Vec d)} (gamma : ℝ) (k : Vec d → Mat d)
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) (K : Set (Vec d)) (hK : IsCompact K)
    (psi : Vec d → Vec d) (a a' : ℝ) :
    Yaglom.IsCurrentPair gamma k u K psi a → Yaglom.IsCurrentPair gamma k u K psi a' → a = a' :=
  SpontaneousStochasticity.Deductions.Results.isCurrentPair_unique gamma k u K hK psi a a'

end SpontaneousStochasticity.Proofs
