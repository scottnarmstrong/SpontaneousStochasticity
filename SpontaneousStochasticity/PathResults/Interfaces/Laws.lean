module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
public import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Selection and duality from stopped occupations of general path laws -/

public section

namespace SpontaneousStochasticity.PathResults

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace Viscous
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

/-- The extra conclusions of Proposition 7.8 beyond the all-cube characterization. -/
@[expose] def viscousContinuityStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ),
    let V := livePathLawFor hd hg j
    Continuous (Function.uncurry V) ∧
    ∀ (ν : Ioi (0 : ℝ)) (L : Family d), markovFamily L →
      (∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
        let Q := triadicCube d M
        ∃ v, represents Q ν a (anchoredStream hg j) (⇑f) v ∧
          EqOn v (occupation L Q a f) (Q : Set (Vec d))) →
      L = V ν

/-- Proposition 7.8. The canonical laws satisfy the full killed-resolvent
identity, including discount zero, have the stated regularity and are uniquely
determined among Markov families by the centered smooth tests alone.
Negating the regular sample gives the other sign. -/
@[expose] def viscousLawsStmt : Prop :=
  viscousContinuityStmt ∧
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ)),
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (fun j => livePathLawFor hd hg j ν)) ∧
    ∀ j : OmegaReg d γ, IsViscousPathFamily hg j ν (livePathLawFor hd hg j ν) ∧
      ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (livePathLawFor hd hg j ν) K ∧ K.IsFellerKernelSemigroup

end

end SpontaneousStochasticity.PathResults
