module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local

/-! # Cutoff energy estimates and the effect of smooth skew fields -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization CoarseObservables Pairing Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- The Caccioppoli estimate used in Lemmas 4.13 and 4.16 and Proposition 5.3.
The coefficient has cutoff m, while the inner cube has any scale j at least m. -/
def cutoffCaccioppoliStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), m ≤ j → ∀ β : ℝ, 0 ≤ β → β ≤ 1/4 →
    ∀ (z : Vec d) (adj : Bool) (ω : ShellSequence d),
      let U := cube z (j+1)
      let s := effectiveDiffusivity P hP m ν
      let Z := relativeCoarseEllipticity (originCube d (j+1)) (centeredFamily ν m z adj ω) (1/4) s
      ∀ (w : H1Function U) (F : Vec d → Vec d), Loaded (coeff ν m adj ω) β w F →
        energy ν s (cube z j) w.grad ≤ ENNReal.ofReal (C * Z ^ 2) *
          (ENNReal.ofReal ((3 : ℝ) ^ (-j)) *
            spatialL2 U (fun x => w.toFun x - volumeAverage U w.toFun) + loadSize j β s U F)

/-- The three local inequalities after Lemma 4.11, specialized to the C²
fields used in Propositions 5.1 and 5.3. The load may be recentered at any
point of the closed cube. The derivative weights stay at scale m. -/
def smoothSkewStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ζ : Vec d → ℝ, IsKernel ζ → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℤ) (k : ℕ) (z : Vec d) (β : ℝ), 0 ≤ β → β ≤ 1/4 →
    ∀ H : Vec d → Mat d, ContDiff ℝ 2 H → (∀ x, (H x).transpose = -H x) →
      let U := cube z (m+k)
      let N := fun (V : Set (Vec d)) (w : Vec d → ℝ) =>
        ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn V (1-β) w
      (∀ w : Vec d → ℝ, pairingHolderSeminormOn (closure U) (1-β) w < ∞ →
        ∀ x₀ ∈ closure U,
        loadSize m β 1 U (fun x => (w x - w x₀) • blockColumnDivergence H x) ≤
          ENNReal.ofReal (C * 3 ^ k) * forcingHolderGauge m 1 U H * N U w) ∧
      ∀ (w : H1Function U), pairingHolderSeminormOn (closure U) (1-β) w.toFun < ∞ →
      ∀ x : Vec d, cube x m ⊆ U →
        let V := cube x m
        let g := smooth ζ m w.grad x
        let D := eLpNorm (fun y => Algsuperdiff.Frozen.Assumptions.ShellField.matrixDerivativeNorm
          (fderiv ℝ H y)) ∞ (volume.restrict V)
        ‖g‖ₑ ≤ ENNReal.ofReal C * N V w.toFun ∧
        ‖smooth ζ m (fun y => matVecMul (H y) (w.grad y)) x -
          HilbertVec.ofVec (matVecMul (H x) g.toVec)‖ₑ ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m) * D * N V w.toFun

end SpontaneousStochasticity.BlockExpansion
