module

public import SpontaneousStochasticity.Interfaces.Gridselect
public import SpontaneousStochasticity.Pathtest.Tests

/-! # Interfaces for moving-start selection and Laplace-test identification -/

public section

namespace SpontaneousStochasticity.Interfaces.Lpselect

open Filter Homogenization MarkovProcess MeasureTheory Resolvent Set
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Gridselect Tight
open scoped BoundedContinuousFunction Topology

noncomputable section

/-- The selected law at each fixed start is the weak limit of the viscous laws. -/
@[expose] def isSelectedPathLaw {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) : Prop :=
  ∀ x : Vec d, Tendsto (fun nu => Viscous.livePathLawFor hd hg j nu x)
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (L x))

/-- The moving-start version of the convergence to the selected law. -/
@[expose] def selectedFromMovingStarts {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) : Prop :=
  ∀ (x : Vec d) (xₙ : ℕ+ → Vec d) (nu : ℕ+ → {r : ℝ // 0 < r}),
    Tendsto xₙ atTop (𝓝 x) → Antitone (fun n => (nu n).1) →
    Tendsto (fun n => (nu n).1) atTop (𝓝 (0 : ℝ)) →
      Tendsto (fun n => Viscous.livePathLawFor hd hg j (nu n) (xₙ n)) atTop (𝓝 (L x))

/-- Existence and uniqueness of the fixed-start family. -/
@[expose] def selectedPathLawExistsUniqueStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
      ∃! L, isSelectedPathLaw hd hg j L

/-- The identification of the Laplace tests.
The composition of one-step limits is represented by the simultaneous iterate limit. -/
@[expose] def selectedTestIdentification {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) : Prop :=
  ∀ (k : ℕ+) (lam : Fin k.val → {r : ℝ // 0 < r})
    (f : Fin k.val → Vec d →ᵇ ℝ), (∀ i, HasCompactSupport (f i)) →
    ∀ x : Vec d,
      let eligible : Set ℕ+ :=
        {M | x ∈ triadicCube d M ∧ (∀ i, tsupport (f i : Vec d → ℝ) ⊆ triadicCube d M)}
      letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
      let Q (M : eligible) := openCube (0 : Vec d) ((3 : ℝ) ^ M.1.val)
      let first : Fin k.val := ⟨0, k.pos⟩
      ∃ u : (M : eligible) → C(closure (Q M : Set (Vec d)), ℝ),
        (∀ M : eligible,
          ∃ load : Fin k.val → KilledBoundedLoad (Q M),
            (∀ i, (load i).1 =ᵐ[volume.restrict (Q M)] (f i : Vec d → ℝ)) ∧
            Closed.isClosedCubeIterateLimit hd hg j false 0 (pow_pos zero_lt_three M.1.val)
              (lam first) (load first) (List.ofFn (fun i => (lam i, load i))).tail (u M)) ∧
        Tendsto (fun M => u M ⟨x, subset_closure M.2.1⟩) (comap Subtype.val atTop)
          (𝓝 (∫ w, Pathtest.pathTest (fun i => (lam i).1) f w ∂(L x).toMeasure))

/-- The selected tests are limits of cube iterates. -/
@[expose] def selectionIdentificationStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
      ∀ L, isSelectedPathLaw hd hg j L → selectedTestIdentification hd hg j L

/-- Moving-start selection and identification. -/
@[expose] def selectionLemmaStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
      ∃ L, isSelectedPathLaw hd hg j L ∧ selectedFromMovingStarts hd hg j L ∧
        selectedTestIdentification hd hg j L

/-- Moving starts select a law depending only on the limit start. -/
@[expose] def selectionConditionalStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
      ∃ L, isSelectedPathLaw hd hg j L ∧ selectedFromMovingStarts hd hg j L

/-- Joint weak-Borel measurability on the selection event. -/
@[expose] def selectionMeasurabilityStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
        ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    let sel := omegaSel gamma cc (omegaTight cc A) (omegaEx k A)
    ∀ (hreg : sel ⊆ OmegaReg d gamma) (neg : Bool) (L : sel → Vec d → PathLaw d),
      (∀ j : sel,
        let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
        isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg sample else sample) (L j)) →
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)

end

end SpontaneousStochasticity.Interfaces.Lpselect
