module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Viscous.Tests.Cube

/-! # Interfaces for simultaneous grids and the selection event -/

public section

namespace SpontaneousStochasticity.Interfaces.Gridselect

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Resolvent Set
open Tight
open scoped BoundedContinuousFunction ENNReal Topology ZeroAtInfty

noncomputable section

/-- The least scale gap. -/
@[expose] def isLimitGridGap (d : ℕ) (c : ℝ) (m : ℤ) (k : ℕ) : Prop :=
  IsLeast {q : ℕ | d + 3 ≤ q ∧ (8 * d * m.natAbs : ℝ) / c ≤ (3 : ℝ) ^ q} k

/-- Existence and uniqueness of the least scale gap. -/
@[expose] def limitGridGapExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (c : ℝ), 0 < c → ∀ m : ℤ, m ≠ 0 → ∃! k, isLimitGridGap d c m k

/-- The inner scale of the limit grid. -/
@[expose] def limitGridInnerScale (m : ℤ) (k : ℕ) : ℤ := m - k

/-- Scale size and failure probability. -/
@[expose] def limitKmStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ProbabilityMeasure (ShellSequence d))
        (A : ℤ → ℤ → Vec d → Set (ShellSequence d)),
        (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          MeasurableSet (A m n z) ∧
            1 - ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ (m - n))) ≤ P.toMeasure (A m n z)) →
        ∀ m : ℤ, m ≠ 0 → ∀ k, isLimitGridGap d c m k →
          (8 * d * m.natAbs : ℝ) / c ≤ (3 : ℝ) ^ k ∧ (3 : ℝ) ^ k ≤ C * m.natAbs ∧
          ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
            let event := A m (limitGridInnerScale m k) z
            let err := ENNReal.ofReal (Real.exp (-(8 * d * m.natAbs : ℝ)))
            1 - err ≤ P.toMeasure event ∧ P.toMeasure eventᶜ ≤ err

/-- The finite grid. -/
@[expose] def limitExitGrid (d : ℕ) (m : ℤ) (R : ℕ+) : Set (Vec d) :=
  triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ ((R.val : ℤ) + m.natAbs))

/-- The event `omegaEx`. The tail starts at a positive index because the scale gap
is defined only for nonzero scales. -/
@[expose] def omegaEx {d : ℕ} (k : {m : ℤ // m ≠ 0} → ℕ)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) : Set (ShellSequence d) :=
  {j | ∀ R : ℕ+, ∃ m₀ : ℕ+, ∀ m : {m : ℤ // m ≠ 0}, m.1.natAbs ≥ m₀.val →
    ∀ z ∈ limitExitGrid d m.1 R, j ∈ A m.1 (limitGridInnerScale m.1 (k m)) z}

/-- The grids succeed eventually on one event. -/
@[expose] def selectionGridEventStmt : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (P : ProbabilityMeasure (ShellSequence d))
    (k : {m : ℤ // m ≠ 0} → ℕ) (A : ℤ → ℤ → Vec d → Set (ShellSequence d)),
    (∀ (m : {m : ℤ // m ≠ 0}) (R : ℕ+), ∀ z ∈ limitExitGrid d m.1 R,
      MeasurableSet (A m.1 (limitGridInnerScale m.1 (k m)) z) ∧
        P.toMeasure (A m.1 (limitGridInnerScale m.1 (k m)) z)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(8 * d * m.1.natAbs : ℝ)))) →
    MeasurableSet (omegaEx k A) ∧ P.toMeasure (omegaEx k A) = 1

/-- The sign and dilation hull. -/
@[expose] def selectionSymmetryHull {d : ℕ} (gamma : ℝ)
    (A : Set (ShellSequence d)) : Set (ShellSequence d) :=
  ⋂ m : ℤ, ⋂ neg : Bool,
    (fun j => if neg then ShellField.negateSequence (Shell.dilate gamma m j)
      else Shell.dilate gamma m j) ⁻¹' A

/-- The hull is full and invariant. -/
@[expose] def selectionSymmetryHullStmt : Prop :=
  ∀ {d : ℕ} (gamma cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d gamma cstar P → ∀ A : Set (ShellSequence d),
      MeasurableSet A → P.toMeasure A = 1 →
      let H := selectionSymmetryHull gamma A
      MeasurableSet H ∧ P.toMeasure H = 1 ∧ H ⊆ A ∧ SignInvariant H ∧
        ∀ m : ℤ, Shell.dilate gamma m ⁻¹' H = H

/-- The selection event. -/
@[expose] def omegaSel {d : ℕ} (gamma : ℝ) (cc tight ex : Set (ShellSequence d)) :
    Set (ShellSequence d) :=
  selectionSymmetryHull gamma (cc ∩ tight ∩ ex)

/-- The zero extension of the one-step closed-cube limit. -/
@[expose] def isZeroKilledResolvent {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : {v : ℝ // 0 < v})
    (f : openCube z r →ᵇ ℝ) (v : C(Vec d, ℝ)) : Prop :=
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let Q := openCube z r
  (∀ x ∉ Q, v x = 0) ∧
    ∃ load : KilledBoundedLoad Q,
      (load.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] Viscous.extendCubeDatum Q f ∧
      Closed.isClosedCubeIterateLimit hd hg j false z hr lam load []
        ⟨fun x => v x, v.continuous.comp continuous_subtype_val⟩

/-- The limiting one-step representative on its source carrier of continuous
closed-cube data. -/
@[expose] def zeroKilledResolventExistsUniqueStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (j : OmegaReg d gamma), j.1 ∈ cc →
    ∀ (m : ℤ) (z : Vec d), z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) →
    ∀ (lam : {v : ℝ // 0 < v}),
      let r : ℝ := (3 : ℝ) ^ m
      let Q := openCube z r
      letI : CompactSpace (closure (Q : Set (Vec d))) :=
        isCompact_iff_compactSpace.mp (Viscous.viscousCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
      ∀ f : C(closure (Q : Set (Vec d)), ℝ),
        let load := (BoundedContinuousFunction.mkOfCompact f).compContinuous
          ⟨fun x : Q => ⟨x.1, subset_closure x.2⟩, continuous_subtype_val.subtype_mk _⟩
        ∃! v, isZeroKilledResolvent hd hg j z (by positivity : 0 < r) lam load v

/-- The fixed-stream convergence premise. -/
@[expose] def killedResolventsConverge {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) : Prop :=
  ∀ (M : ℕ+) (lam : {v : ℝ // 0 < v})
    (f : C₀(triadicCube d M, ℝ)),
    ∃ v, isZeroKilledResolvent hd hg j 0 (by positivity) lam f.toBCF v

/-- The selection event carries both premises. -/
@[expose] def selectionSelectionEventStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (gamma cstar : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d gamma cstar P →
    ∀ (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
      ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ∀ (A : ℤ → ℤ → Vec d → Set (ShellSequence d)),
        (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
        ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
          let tight := omegaTight cc A
          let ex := omegaEx k A
          let sel := omegaSel gamma cc tight ex
          MeasurableSet sel ∧ P.toMeasure sel = 1 ∧ sel ⊆ cc ∩ tight ∩ ex ∧
          SignInvariant sel ∧ (∀ m : ℤ, Shell.dilate gamma m ⁻¹' sel = sel) ∧
          ∃ hreg : sel ⊆ OmegaReg d gamma, ∀ (j : sel) (neg : Bool),
            let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
            let signed := if neg then Gauge.negateOmegaReg sample else sample
            killedResolventsConverge hd hg signed ∧ viscousTightFromCompacts hd hg signed

end

end SpontaneousStochasticity.Interfaces.Gridselect
