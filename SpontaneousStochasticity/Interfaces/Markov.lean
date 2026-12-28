module

public import SpontaneousStochasticity.Interfaces.Lpselect
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import MarkovProcess.Path.Shift
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Interfaces for the Markov, Feller and duality properties of the limit -/

public section

namespace SpontaneousStochasticity.Interfaces.Markov

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Gridselect Lpselect Tight
open scoped BoundedContinuousFunction NNReal Topology RealInnerProductSpace

noncomputable section

/-- Continuity of the selected inviscid law and its deterministic restart identity. -/
@[expose] def deterministicRestartStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d},
    IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hreg L →
    ∀ j : A, Continuous (L j) ∧
      ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L j x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L j (w t)).toMeasure) ∂(L j x).toMeasure

/-- Locally uniform Lévy–Prokhorov convergence, using a compatible metric on path space. -/
@[expose] def selectedCompactUniform {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) : Prop :=
  letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  ∀ K : Set (Vec d), IsCompact K →
    ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ nu : {r : ℝ // 0 < r}, nu.1 < delta → ∀ x ∈ K,
        levyProkhorovDist (Viscous.livePathLawFor hd hg j nu x).toMeasure (L x).toMeasure < eps

/-- Initial position, continuity and uniform convergence. -/
@[expose] def selectionCompactUniformStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ j : OmegaReg d gamma, j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ neg : Bool,
      let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        (∀ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧
        Continuous L ∧ selectedCompactUniform hd hg sample L

/-- The limit Markov identity and its measurable extension. -/
@[expose] def limitMarkovStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ j : OmegaReg d gamma, j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ neg : Bool,
      let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        let transition (s : ℝ≥0) (f : Vec d → ℝ) (x : Vec d) :=
          ∫ w, f (w s) ∂(L x).toMeasure
        (∀ (x : Vec d) (t s : ℝ≥0) (l : ℕ) (r : Fin l → ℝ≥0),
          Monotone r → (∀ i, r i ≤ t) →
          ∀ (f : Vec d →ᵇ ℝ) (g : Fin l → Vec d →ᵇ ℝ),
            let Xi (w : ContinuousPath (Vec d)) := ∏ i, g i (w (r i))
            (∫ w, Xi w * f (w (t + s)) ∂(L x).toMeasure) =
              ∫ w, Xi w * transition s f (w t) ∂(L x).toMeasure) ∧
        (∀ (x : Vec d) (t s : ℝ≥0) (Xi : ContinuousPath (Vec d) → ℝ),
          Measurable[ContinuousPath.canonicalFiltration t] Xi →
          Bornology.IsBounded (range Xi) →
          ∀ f : Vec d → ℝ, Measurable f → Bornology.IsBounded (range f) →
            (∫ w, Xi w * f (w (t + s)) ∂(L x).toMeasure) =
              ∫ w, Xi w * transition s f (w t) ∂(L x).toMeasure) ∧
        (∀ (t s : ℝ≥0) (f : Vec d → ℝ), Measurable f → Bornology.IsBounded (range f) →
          transition (t + s) f = transition t (transition s f)) ∧
        ∀ t : ℝ≥0, transition t (fun _ => 1) = fun _ => 1

/-- A Feller semigroup and strong Markov path family. -/
@[expose] def selectionFellerStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ j : OmegaReg d gamma, j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ neg : Bool,
      let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K ∧ K.IsFellerKernelSemigroup

/-- The two integral identities for a stream and its reversal. -/
@[expose] def selectedLebesgueDuality {d : ℕ} (Lplus Lminus : Vec d → PathLaw d) : Prop :=
  ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
    let Pplus (x : Vec d) := ∫ w, f (w t) ∂(Lplus x).toMeasure
    let Pminus (x : Vec d) := ∫ w, g (w t) ∂(Lminus x).toMeasure
    Integrable Pplus volume ∧
    (∫ x, g x * Pplus x) = (∫ x, f x * Pminus x) ∧
    (∫ x, Pplus x) = ∫ x, f x

/-- Lebesgue invariance and adjoint contractions. -/
@[expose] def selectionDualityStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ j : OmegaReg d gamma, j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ Lplus Lminus, isSelectedPathLaw hd hg j Lplus →
      isSelectedPathLaw hd hg (Gauge.negateOmegaReg j) Lminus →
      selectedLebesgueDuality Lplus Lminus ∧ selectedLebesgueDuality Lminus Lplus ∧
      ∀ t : ℝ≥0,
        let H := Lp ℝ 2 (volume : Measure (Vec d))
        ∃ U V : H →L[ℝ] H, ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧
          (∀ u v : H, @inner ℝ H _ v (U u) = @inner ℝ H _ (V v) u) ∧
          ∀ (f : Vec d →ᵇ ℝ), HasCompactSupport f → ∀ u : H,
            (u : Vec d → ℝ) =ᵐ[volume] f →
              ((U u : Vec d → ℝ) =ᵐ[volume] fun x => ∫ w, f (w t) ∂(Lplus x).toMeasure) ∧
              ((V u : Vec d → ℝ) =ᵐ[volume] fun x => ∫ w, f (w t) ∂(Lminus x).toMeasure)

end

end SpontaneousStochasticity.Interfaces.Markov
