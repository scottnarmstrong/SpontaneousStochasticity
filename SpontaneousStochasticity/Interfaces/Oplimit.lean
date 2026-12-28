module

public import SpontaneousStochasticity.Interfaces.Occupation
public import SpontaneousStochasticity.Interfaces.Smoothrate
public import SpontaneousStochasticity.Cellprob.CellEvent

/-! # The common current event and the killed operator-norm rate -/

public section

namespace SpontaneousStochasticity.Interfaces.Oplimit

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology
open Occupation

/-- The intersection defining the current event.
Selection and killed identification use the same event `Astar`. The dissipation event
`Adiss` is the event for both signs. -/
@[expose] noncomputable def omegaCur {d : ℕ} (gamma : ℝ)
    (cells : ℕ+ → Set (ShellSequence d))
    (Aop Astar Adiss : Set (ShellSequence d)) : Set (ShellSequence d) :=
  OmegaReg d gamma ∩ (⋂ M, cells M) ∩ Aop ∩ Astar ∩ Adiss

/-- The factor conditions on the full cell event for the cube of scale `M`,
using the interval factors. The interval estimates follow from these factors. -/
@[expose] def isCurrentsCellEvent {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+)
    (A : Set (ShellSequence d)) : Prop :=
  ∀ (j : OmegaReg d gamma), j.1 ∈ A →
    let Q := originCube d (M : ℕ)
    let K := Cellprob.cellDyadicFactor hg j Q
    (∀ i, K i < ⊤) ∧ liminf K atTop < ⊤ ∧
      (⨆ i : ℕ, K i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
      ∀ eta : ℝ, 0 < eta →
        liminf (fun i => Cellprob.cellCostFactor hg j Q (Cellprob.cellDyadicViscosity i) eta)
          atTop < ⊤

/-- The intersection of the named full events is measurable and full. -/
@[expose] def currentsEventStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d gamma cstar P →
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d)),
    (∀ M, MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1) →
    MeasurableSet Aop → P.toMeasure Aop = 1 →
    MeasurableSet Astar → P.toMeasure Astar = 1 →
    MeasurableSet Adiss → P.toMeasure Adiss = 1 →
      MeasurableSet (omegaCur gamma cells Aop Astar Adiss) ∧
        P.toMeasure (omegaCur gamma cells Aop Astar Adiss) = 1

/-- Fix one increasing sequence of indices and one finite bound before
choosing any load, set, time or discount. -/
@[expose] def currentsBoundedViscositiesStmt : Prop :=
  ∀ (d : ℕ) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d)),
    (∀ M, isCurrentsCellEvent hg M (cells M)) →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ M : ℕ+,
      ∃ (indices : ℕ → ℕ) (Kbar : ℝ≥0∞), StrictMono indices ∧ Kbar < ⊤ ∧
        ∀ k, Cellprob.cellDyadicFactor hg j (originCube d (M : ℕ)) (indices k) ≤ Kbar

/-- The rate on the current event has exponent `κ/(24d)`. -/
@[expose] def operatorRateLemmaStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (kappa : ℝ), 0 < kappa →
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc →
    Smoothrate.isOperatorRateEvent hg P kappa Acc Aop →
    (∀ M, isCurrentsCellEvent hg M (cells M)) →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool) (M : ℕ+),
      let sample := if reverse then Resolvent.killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
        (∀ lam, ∀ h : 0 < lam, ∀ nu,
          isViscousKilledOperator hg sample M lam h.le nu (Rpos lam nu)) →
        (∀ lam, ∀ h : 0 < lam, Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, h⟩ (Rzero lam)) →
        ∀ lam > 0, ∃ C : ℝ, ∀ nu : {r : ℝ // 0 < r}, nu.1 ≤ 1 →
          ‖Rpos lam nu - Rzero lam‖ ≤ C * nu.1 ^ (kappa / (24 * (d : ℝ)))

end SpontaneousStochasticity.Interfaces.Oplimit
