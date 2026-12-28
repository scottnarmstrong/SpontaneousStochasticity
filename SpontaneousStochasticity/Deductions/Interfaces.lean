module

public import SpontaneousStochasticity.Chain.Cover
public import SpontaneousStochasticity.Interfaces.Smoothrate
public import SpontaneousStochasticity.PathResults.Interfaces.FixedTime
public import SpontaneousStochasticity.PathResults.Interfaces.Response
public import SpontaneousStochasticity.UniformRates.Interfaces.Closed

/-! # Common operator limits, prescribed crossings and the two-frequency signal -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Homogenization MeasureTheory Set Gauss Viscous PathResults UniformRates
open scoped ENNReal NNReal

noncomputable section

/-- Both operator limits of Proposition 7.3 on each lattice cube. -/
def LatticeLimits {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ 1/32) (p : ℝ) (j : OmegaReg d γ) : Prop :=
  ∀ (M : ℤ) (n : Fin d → ℤ) (lam : Ioi (0 : ℝ)),
    let z : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
    cubeLimits hd hg j z (zpow_pos zero_lt_three M) lam p

/-- Proposition 7.3 with the exponent chosen by Proposition 2.5. -/
def latticeStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hc : 0 < cstar),
    letI : NeZero d := ⟨by omega⟩
    ∃ κ, isRateExponent d cstar hc κ ∧
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1)
      (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧ E ⊆ OmegaReg d γ ∧
        ∀ j : OmegaReg d γ, j.1 ∈ E →
          LatticeLimits hd ⟨hγ.1, hγ.2.trans g.2.2⟩ (κ / (4 * (d : ℝ))) j

/-- Finite iterates converge on the same event, without a new exceptional set. -/
def iteratesStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (p : ℝ), 0 < p → ∀ (P : ProbabilityMeasure (ShellSequence d)) (E : Set (ShellSequence d)),
    MeasurableSet E → P.toMeasure E = 1 → E ⊆ OmegaReg d γ →
    (∀ j : OmegaReg d γ, j.1 ∈ E → LatticeLimits hd hg p j) →
    Interfaces.Closed.isClosedCubeEvent hd hg P E

/-- The matrix estimate for cube indicators follows on the operator event
of Proposition 7.3, with no second probability argument. -/
def iteratesRateStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (p : ℝ), 0 < p → ∀ (P : ProbabilityMeasure (ShellSequence d)) (E : Set (ShellSequence d)),
    Interfaces.Closed.isClosedCubeEvent hd hg P E →
    (∀ j : OmegaReg d γ, j.1 ∈ E → LatticeLimits hd hg p j) →
    Interfaces.Smoothrate.isOperatorRateEvent hg P p E E

/-- Lemma 9.6 with the low-shell estimate left explicit so that the comparison
events use exactly the two constants supplied by Lemma 9.5. -/
def prefixStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∀ (reg inj ε c : ℝ), 0 < reg → 0 < inj → ε ∈ Ioc (0 : ℝ) (1/4) → 0 < c →
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ ∧ γ ≤ g.1 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Ioi (0 : ℝ)),
    (∀ y : Vec d, P.toMeasure (Localexit.localexitLowShellEvent
      (CoarseObservables.cutoffABKModel P hP ν) reg y ε)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ))))) →
    ∀ e : Vec d, euclideanNorm e = 1 → ∀ N : ℕ,
      ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤ P.toMeasure
        (⋂ i < N, Localexit.localexitComparisonEvent hP ν reg inj (Chain.chainCenter e i) ε)

/-- The real first-order signal in Step 2 of Proposition 2.12. -/
def signal {d : ℕ} (i : Fin d) (R t : ℝ) (j : ShellSequence d) : ℝ :=
  Real.exp 6 * R / 4 * (Real.exp (-2) * (firstVariation i 2 R t j).im -
    2 * Real.exp (-5) * (firstVariation i 1 R t j).im)

/-- The first absolute moment is bounded below uniformly on the normalized
time scale in Proposition 2.12. -/
def signalStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ cstar : ℝ, 0 < cstar → ∃ c : ℝ, 0 < c ∧
  ∀ (γ : ℝ), 0 < γ ∧ γ ≤ 1/32 → ∀ P : ProbabilityMeasure (ShellSequence d),
    ShellLaw d γ cstar P → ∀ (i : Fin d) (R t : ℝ), R ∈ Ico (1 : ℝ) 3 → 0 < t →
    Integrable (signal i R t) P.toMeasure ∧
    c * t ≤ ∫ j, |signal i R t j| ∂P.toMeasure

/-- Positive-viscosity estimate on the unit scale of Proposition 2.10.
One event controls every center, radius and bounded Lipschitz observation. -/
def unitGaussianStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∃ Cd : ℝ, 0 < Cd ∧
  ∀ (cstar : ℝ) (hc : 0 < cstar), ∃ (g : Ioc (0 : ℝ) (1/32)) (C : ℝ), 0 < C ∧
  ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
    ∀ (t : ℝ≥0) (ht : 0 < t),
      Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) 0 →
    ∀ p : ℝ, 1 ≤ p → ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 →
      ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
        MeasurableSet E ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure E ∧
        ∀ j, ∀ hj : j ∈ E, gaussianBounds Cd C (gaussianError γ p)
          (rescaledTimeLaw hg hc t ht (livePathLawFor hd hg ⟨j, hE hj⟩ ν 0))

end

end SpontaneousStochasticity.Deductions
