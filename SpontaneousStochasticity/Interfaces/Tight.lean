module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import Mathlib.MeasureTheory.Measure.Tight
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice

/-! # Interfaces for the small-viscosity exit bound and tightness -/

public section

namespace SpontaneousStochasticity.Interfaces.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Resolvent Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

/-- The discount at scale `n`. -/
@[expose] def tightnessDiscount (gamma : ℝ) (n : ℤ) : ℝ :=
  (3 : ℝ) ^ (-(2 - gamma) * ((n : ℝ) - 1))

/-- The exits event, with the threshold data and the positive-viscosity exit events of Proposition
7.10 as arguments. -/
@[expose] def tightnessExitEvent {d : ℕ} (gamma : ℝ)
    (cc : Set (ShellSequence d))
    (D : {r : ℝ // 0 < r} → ℤ → Vec d → Set (ShellSequence d))
    (S : {r : ℝ // 0 < r} → ℤ → Vec d → ShellSequence d → ℝ≥0∞)
    (u₀ : ℝ) (m n : ℤ) (z : Vec d) : Set (ShellSequence d) :=
  let nu (l : ℕ+) : {r : ℝ // 0 < r} :=
    ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by positivity⟩
  cc ∩ (⋂ l : ℕ+, D (nu l) m z) ∩
    {j | ∃ᶠ l : ℕ+ in atTop, S (nu l) m z j ≤ ENNReal.ofReal (u₀ * (3 : ℝ) ^ (m - n))}

/-- The small-viscosity exit event and both conclusions for one cube. -/
@[expose] def isSmallViscosityExitEvent {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (c : ℝ) (m n : ℤ) (z : Vec d) (A : Set (ShellSequence d)) : Prop :=
  letI : NeZero d := ⟨by omega⟩
  let lam := tightnessDiscount gamma n
  let outer := openCube z ((3 : ℝ) ^ m)
  let inner := closure (openCube z ((3 : ℝ) ^ (m - 1)) : Set (Vec d))
  MeasurableSet A ∧ 1 - ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ (m - n))) ≤ P.toMeasure A ∧
  ∃ hreg : A ⊆ OmegaReg d gamma,
    ∀ j : A,
      (∃ nu₀ : ℝ, 0 < nu₀ ∧ nu₀ ≤ (3 : ℝ) ^ (gamma * n) ∧
        ∀ (negative : Bool) (x : Vec d), x ∈ inner → ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ nu₀ →
          ∀ t : ℝ≥0, 0 < t →
            let sample := if negative then Gauge.negateOmegaReg ⟨j.1, hreg j.2⟩ else ⟨j.1, hreg j.2⟩
            (Viscous.livePathLawFor hd hg sample nu x).toMeasure
              {w | ContinuousPath.exitTime outer w ≤ (t : ℝ≥0∞)} ≤
              ENNReal.ofReal (Real.exp (lam * (t : ℝ) - c * (3 : ℝ) ^ (m - n)))) ∧
      ∀ negative : Bool,
        let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
        ∃ (f : KilledBoundedLoad outer) (v : C(closure (outer : Set (Vec d)), ℝ)),
          (f.1 : Vec d → ℝ) =ᵐ[volume.restrict outer] (fun _ => (1 : ℝ)) ∧
          Closed.isClosedCubeIterateLimit hd hg sample negative z (zpow_pos zero_lt_three m)
            ⟨lam, by exact Real.rpow_pos_of_pos zero_lt_three _⟩ f [] v ∧
          ∀ x : closure (outer : Set (Vec d)), (x : Vec d) ∈ inner →
            1 - lam * v x ≤ Real.exp (-2 * c * (3 : ℝ) ^ (m - n))

/-- Two-sign exit control on one event. -/
@[expose] def tightnessIStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1),
        ∃ c : ℝ, 0 < c ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            ∀ (m n : ℤ), (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
              ∃ A, isSmallViscosityExitEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ P c m n z A

/-- The tightness event, built from the set `cc` and the exit events `A` at large scales. -/
@[expose] def omegaTight {d : ℕ} (cc : Set (ShellSequence d))
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) : Set (ShellSequence d) :=
  cc ∩ {j | ∀ᶠ m : ℤ in atTop, (d : ℤ) + 3 ≤ m ∧ j ∈ A m 0 0} ∩
    {j | ∀ (m : ℤ) (R : ℕ+), ∀ᶠ k : ℤ in atTop, (d : ℤ) + 3 ≤ k ∧
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R.val : ℤ)), j ∈ A m (m - k) z}

/-- The countable event has full measure. -/
@[expose] def omegaTightStmt : Prop :=
  ∀ {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)), MeasurableSet cc → P.toMeasure cc = 1 →
    ∀ (c : ℝ), 0 < c →
      ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
        (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          MeasurableSet (A m n z) ∧
            P.toMeasure (A m n z)ᶜ ≤ ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ (m - n)))) →
        MeasurableSet (omegaTight cc A) ∧ P.toMeasure (omegaTight cc A) = 1

/-- Tightness from compact sets, at a fixed sign. -/
@[expose] def viscousTightFromCompacts {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) : Prop :=
  ∀ K : Set (Vec d), IsCompact K →
    IsTightMeasureSet {μ | ∃ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 ∧
      ∃ x ∈ K, μ = (Viscous.livePathLawFor hd hg j nu x).toMeasure}

/-- The pointwise assertion on the named tightness event. -/
@[expose] def tightnessOnOmegaTightStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
        ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
      ∀ j : OmegaReg d gamma, j.1 ∈ omegaTight cc A →
      ∀ neg : Bool, viscousTightFromCompacts hd hg (if neg then Gauge.negateOmegaReg j else j)

/-- Compact-start tightness for both signs almost surely. -/
@[expose] def tightnessIiStmt : Prop :=
  tightnessOnOmegaTightStmt ∧
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
          ∀ negative : Bool,
            viscousTightFromCompacts hd ⟨hg.1, hg.2.trans g₀.2.2⟩
              (if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩)

end

end SpontaneousStochasticity.Interfaces.Tight
