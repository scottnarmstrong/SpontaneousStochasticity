module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsBalance
import MarkovProcess.Path.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution
import SpontaneousStochasticity.Deductions.Results.AdditionalRoots

/-! Proof of `SpontaneousStochasticity.Yaglom.twoPointBalance` (Section 12). -/

public section

namespace SpontaneousStochasticity.Proofs

open SpontaneousStochasticity.Yaglom
open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

theorem twoPointBalance (d : ℕ) (_hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (lam nu : PosReal) (f : WholeL2 d) :
    (∀ h : SmoothStream d, ∃! w : H1Pair d, IsSmoothResolvent h nu lam f w) ∧
    (∀ h w, IsSmoothResolvent h nu lam f w → ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d) ∧
      IsBalance nu lam f w r (smoothFlux h w.1 r)) ∧
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ IsBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) :=
  SpontaneousStochasticity.Deductions.Results.twoPointBalance d _hd gamma hg lam nu f

end SpontaneousStochasticity.Proofs
