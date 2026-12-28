module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsL2PathOrbit
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import MarkovProcess.Semigroup.Basic

/-! # Whole-space scalar semigroup interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Invariance

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory
open scoped ENNReal NNReal

/-- The nonnegative Borel integral identity for Lebesgue invariance. -/
@[expose] def hasDissipationLebesgueInvariance {d : ℕ} (L : Vec d → PathLaw d) : Prop :=
  ∀ (t : ℝ≥0) (f : Vec d → ℝ≥0∞), Measurable f →
    (∫⁻ x : Vec d, ∫⁻ w, f (w t) ∂(L x).toMeasure) = ∫⁻ x, f x

/-- The strongly continuous contraction semigroup specified by the path
expectations for every Borel representative. -/
@[expose] def isWholeSpacePathSemigroup {d : ℕ} (L : Vec d → PathLaw d)
    (S : StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))) : Prop :=
  ∀ f, IsL2PathOrbit L ⊤ f (fun t => S t f) ∧
    ∀ g : Vec d → ℝ, Measurable g → (∀ᵐ x ∂volume, g x = f x) →
      ∀ t, ∀ᵐ x ∂volume,
        Integrable (fun w : ContinuousPath (Vec d) => g (w t)) (L x).toMeasure ∧
        S t f x = ∫ w, g (w t) ∂(L x).toMeasure

/-- Borel Lebesgue invariance. -/
@[expose] def dissInvarianceStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    let viscous := Viscous.livePathLawFor hd hg
    (∀ j nu, hasDissipationLebesgueInvariance (viscous j nu)) ∧
    ∀ (P : ProbabilityMeasure (ShellSequence d))
      (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
      (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
        ∀ j, hasDissipationLebesgueInvariance (L j)

/-- Existence and uniqueness of the L² extension. -/
@[expose] def wholeSpacePathSemigroupExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    let viscous := Viscous.livePathLawFor hd hg
    (∀ j nu, ∃! S, isWholeSpacePathSemigroup (viscous j nu) S) ∧
    ∀ (P : ProbabilityMeasure (ShellSequence d))
      (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
      (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
        ∀ j, ∃! S, isWholeSpacePathSemigroup (L j) S

/-- Both path semigroups extend to real L². -/
@[expose] def ideasCurrentsSemigroupsStmt : Prop := wholeSpacePathSemigroupExistsUniqueStmt

/-- Invariance and strong L² continuity. -/
@[expose] def dissInvarianceIiStmt : Prop :=
  dissInvarianceStmt ∧ ideasCurrentsSemigroupsStmt

end SpontaneousStochasticity.Interfaces.Invariance
