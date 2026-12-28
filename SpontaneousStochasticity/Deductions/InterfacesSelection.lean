module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
public import SpontaneousStochasticity.Deductions.Interfaces

/-! # Pointwise selection and full events for the path laws -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Gridselect Interfaces.Event Interfaces.Tight Interfaces.Lpselect
open scoped ENNReal NNReal Topology

/-- Proposition 2.6 on the grid of Lemma 7.13 at the specified sample. -/
def gridTightStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (c : ℝ) (k : ℕ → ℕ), c ∈ Ioc (0 : ℝ) 1 →
    (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) →
    ∀ j : OmegaReg d γ, gridBounds hd hg c k j → ∀ b : Bool,
      viscousTightFromCompacts hd hg (if b then Gauge.negateOmegaReg j else j)

/-- The selected family of Proposition 2.7 before imposing symmetry.
The extra far-field hypothesis is needed only for the Feller conclusion. -/
def sampleSelectionStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
    let V := livePathLawFor hd hg j
    ∃ (L : Family d) (K : SubMarkovKernelSemigroup (Vec d)),
      isSelectedPathLaw hd hg j L ∧ selectedFromMovingStarts hd hg j L ∧
      Continuous L ∧ IsStrongMarkovPathFamily L K ∧
      (∀ x, Tendsto (fun p : Ioi (0 : ℝ) × Vec d => V p.1 p.2)
        (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (L x))) ∧
      ((∀ R : ℝ, 0 < R → ∀ T : ℝ≥0, 0 < T →
        Tendsto (fun x => limsup (fun ν => (V ν x).toMeasure (arrival R T))
          (comap Subtype.val (𝓝[>] (0 : ℝ)))) (cocompact (Vec d)) (𝓝 0)) →
        K.IsFellerKernelSemigroup)

/-- Null occupation in Proposition 2.9 on the operator event at a single
sample and for every pointwise limit family. -/
def nullAtLimitStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (p : ℝ), 0 < p → LatticeLimits hd hg p j →
    ∀ L : Family d, isSelectedPathLaw hd hg j L →
    ∀ (x : Vec d) (Z : Set (Vec d)), MeasurableSet Z → volume Z = 0 →
      (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
        ∂(L x).toMeasure) = 0

/-- The two conclusions of Proposition 2.9(iv) on a common restriction
of any full selection event, before choosing a sign or a starting point. -/
def polarEventStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1)
      (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
    ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Family d),
      IsInviscidLimitFamily P (livePathLawFor hd hg) A hA L →
      ∃ B, B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
      ∀ j : A, j.1 ∈ B →
        (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
          ∀ w : C(Icc (0 : ℝ≥0) T, Vec d),
            (L j x).toMeasure {p | ∀ t : Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
        ∀ x y, (L j x).toMeasure {w | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0

end SpontaneousStochasticity.Deductions
