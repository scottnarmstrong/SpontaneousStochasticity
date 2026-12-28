module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Covariance.Laws
public import SpontaneousStochasticity.UniformRates.Estimates

public import SpontaneousStochasticity.Deductions.Diffusion.Main
public import SpontaneousStochasticity.Deductions.Dynkin.Main
public import SpontaneousStochasticity.Deductions.Interior.Main
public import SpontaneousStochasticity.Deductions.Approximation.Main
public import SpontaneousStochasticity.Deductions.Viscosity.Main
public import SpontaneousStochasticity.Deductions.Assembly
public import SpontaneousStochasticity.PathResults.Assembly.Comparison
public import SpontaneousStochasticity.PathResults.Occupation.Main
public import SpontaneousStochasticity.PathResults.StoppedUniqueness.Main
public import SpontaneousStochasticity.PathResults.StoppedLimit.Main
public import SpontaneousStochasticity.PathResults.Selection.Main
public import SpontaneousStochasticity.PathResults.Containment.Main
public import SpontaneousStochasticity.PathResults.UnitSource.Main
public import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
public import SpontaneousStochasticity.Viscous.Tests.Uniqueness
public import SpontaneousStochasticity.Deductions.Chain.Viscous

/-! # Positive-viscosity path laws -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open PathResults Homogenization MeasureTheory MarkovProcess

/-- Lemma 3.6: Hölder continuity on each closed cube. -/
theorem cubeRegularity : UniformRates.cubeHolderStmt := UniformRates.cubeRegularity

/-- Lemma 7.5: stopped occupations determine the law. -/
theorem occupationMartingale : occupationMartingaleStmt := PathResults.Occupation.occupationMartingale

/-- Lemma 7.5: uniqueness for the stopped martingale tests. -/
theorem stoppedUniqueness : stoppedUniquenessStmt := PathResults.StoppedUniqueness.stoppedUniqueness

/-- Lemma 7.5: passage to stopped occupations in the limit. -/
theorem stoppedLimit : stoppedLimitStmt := StoppedLimit.stoppedLimit occupationMartingale

/-- Lemma 7.5: selection with moving starting points. -/
theorem selectionOfLaws : PathResults.selectionStmt := PathResults.Selection.selection stoppedLimit stoppedUniqueness

/-- Lemma 7.7: comparison for the unit source. -/
theorem unitSource : unitSourceStmt := UnitSource.unitSource cubeRegularity

/-- Lemma 7.7: discounted exit estimate. -/
theorem containment : containmentStmt := Containment.containment unitSource

/-- Lemmas 3.4 and 3.5: coercivity and comparison. -/
theorem comparison : comparisonStmt := PathResults.comparison

/-- Smooth diffusions constructed from Brownian paths. -/
theorem smoothDiffusions : smoothDiffusionsStmt := Diffusion.smoothDiffusions

/-- Discounted generator formula for smooth diffusions. -/
theorem dynkin : dynkinStmt := Dynkin.dynkin

/-- Killed occupations for smooth diffusions. -/
theorem smoothKilled : smoothKilledStmt :=
  Interior.smoothKilled dynkin cubeRegularity

/-- Approximation by smooth streams. -/
theorem smoothApproximation : smoothApproximationStmt := Approximation.smoothApproximation

/-- Uniform compactness and convergence of smooth occupations. -/
theorem smoothSelectionData : smoothSelectionDataStmt :=
  Approximation.smoothSelectionData comparison cubeRegularity containment

/-- Proposition 7.8: construction by smooth approximation. -/
theorem construction : constructionStmt := SpontaneousStochasticity.Viscous.construction

/-- Proposition 7.8: the family chosen from the construction by smooth approximation
has the stated properties. -/
theorem viscousLaws : viscousLawsStmt := Covariance.viscousLaws

/-- Proposition 7.8: continuity and uniqueness from centered occupations. -/
theorem viscousContinuity : viscousContinuityStmt := viscousLaws.1

/-- Proposition 7.8: existence and uniqueness. -/
theorem existsUniqueViscousPathFamily {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! L : Vec d → PathLaw d, IsViscousPathFamily hgamma j nu L := by
  let : NeZero d := ⟨by omega⟩
  let h := ((viscousLaws.2 d hd gamma hgamma nu).2 j).1
  exact ⟨_, h, fun _ hL => SpontaneousStochasticity.Viscous.isViscousPathFamily_unique hd hL h⟩

/-- Proposition 7.8: measurability and Feller properties. -/
theorem viscousPathFamily_properties {d : ℕ} (_hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu : {v : ℝ // 0 < v}) :
    ∃ L : OmegaReg d gamma → Vec d → PathLaw d,
      (∀ j, IsViscousPathFamily hgamma j nu (L j)) ∧
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
      ∀ j, ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup := by
  obtain ⟨hM, hL⟩ := viscousLaws.2 d _hd gamma hgamma nu
  exact ⟨_, fun j => (hL j).1, hM, fun j => (hL j).2⟩

/-- Proposition 7.8: any family of viscous laws equals the chosen family. -/
theorem canonicalFamily_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    {V : OmegaReg d γ → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ j ν, IsViscousPathFamily hg j ν (V j ν)) :
    V = SpontaneousStochasticity.Viscous.livePathLawFor hd hg := by
  funext j ν
  exact Chain.identify hd hg j ν viscousLaws (hV j ν)

end SpontaneousStochasticity.Deductions.Results
