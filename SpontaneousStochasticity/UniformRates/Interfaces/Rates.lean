module

public import SpontaneousStochasticity.Interfaces.Contract

/-! # The common exponent and the two random suprema for the killed resolvent -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ}

/-- The whole closed unit ball of bounded data, represented in scalar L². -/
abbrev UnitLoad (Q : Set (Vec d)) :=
  {f : KilledBoundedLoad Q // eLpNorm f.1 ∞ (volume.restrict Q) ≤ 1}

variable [NeZero d] {γ : ℝ}

/-- The absolute gradient pairing at one viscosity, before the expectation. -/
@[expose] noncomputable def gradientSup (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (M : ℕ+) (lam ν : Ioi (0 : ℝ)) (j : ShellSequence d) : ℝ≥0∞ :=
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let R (w : ShellSequence d) (f : UnitLoad Q) :=
    killedResolventOnSamples hg w 0 r ν.2 lam.2.le f.1.1
  ⨆ (f : UnitLoad Q) (g : UnitLoad Q), ENNReal.ofReal
    |ν.1 * inner ℝ (gradient (R (ShellField.negateSequence j) g)) (gradient (R j f))|

/-- Supremum of the L∞ to L¹ operator norms over the entire square of
positive viscosities up to ν. The L¹ norm uses unnormalized volume. -/
@[expose] noncomputable def resolventSup (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (M : ℕ+) (lam ν : Ioi (0 : ℝ)) (j : ShellSequence d) : ℝ≥0∞ :=
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let R (t : Ioi (0 : ℝ)) (f : UnitLoad Q) :=
    toL2 (killedResolventOnSamples hg j 0 r t.2 lam.2.le f.1.1)
  ⨆ (μ : Ioi (0 : ℝ)) (μ' : Ioi (0 : ℝ)), ⨆ _ : μ ≤ ν, ⨆ _ : μ' ≤ ν, ⨆ f : UnitLoad Q,
    eLpNorm (R μ f - R μ' f : ScalarL2 Q) 1 (volume.restrict Q)

/-- The regularity constant of Proposition 2.2, fixed before the choice
of disorder, shell law, scale and viscosity. -/
noncomputable abbrev regularityConstant (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :=
  (CutoffRegularity.cutoff_regularity d cstar hc).choose_spec.choose_spec.choose

/-- The first estimate of Proposition 2.5 at one disorder parameter. -/
@[expose] def sensitivityBound (d : ℕ) (cstar Creg γ κ C : ℝ) : Prop :=
  ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Ioi (0 : ℝ)),
    ENNReal.ofReal (Interfaces.Contract.cutoffSensitivity P hP m ν) +
      ENNReal.ofReal (Real.sqrt γ) * Pairing.localPairingFourthMoment hP Creg m ν ≤
        ENNReal.ofReal (C * (ν.1 / (effectiveDiffusivity P hP m ν : ℝ)) ^ κ)

/-- The second estimate of Proposition 2.5 for one cube and discount. -/
@[expose] def gradientBound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (κ K : ℝ) : Prop :=
  ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 →
    (∫⁻ j, gradientSup hg M lam ν j ∂P.toMeasure) ≤ ENNReal.ofReal (K * ν.1 ^ κ)

/-- The third estimate of Proposition 2.5 for one cube and discount. -/
@[expose] def resolventBound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (κ K : ℝ) : Prop :=
  ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 →
    (∫⁻ j, resolventSup hg M lam ν j ∂P.toMeasure) ≤ ENNReal.ofReal (K * ν.1 ^ κ)

/-- One exponent works in all three bounds of Proposition 2.5. The two
resolvent constants can be chosen uniformly above any positive discount floor. -/
@[expose] def isRateExponent (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar)
    (κ : ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧ ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀),
      sensitivityBound d cstar (regularityConstant d cstar hc) γ κ C ∧
      ∀ (M : ℕ+) (l : Ioi (0 : ℝ)), ∃ K : ℝ, 0 < K ∧
        ∀ (lam : Ioi (0 : ℝ)), l ≤ lam →
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          gradientBound ⟨hg, hs.trans hcap⟩ P M lam κ K ∧
          resolventBound ⟨hg, hs.trans hcap⟩ P M lam κ K

/-- Proposition 2.5. A single power controls sensitivity, the expected
supremum of the gradient pairings and the expected operator oscillation. -/
@[expose] def rateStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hc : 0 < cstar),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ κ : ℝ, isRateExponent d cstar hc κ

/-- Proposition 2.5, passage from the sensitivity estimate to the gradient
pairing by summing the contributions of all boundary distances. -/
@[expose] def gradientRateStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (cstar : ℝ) (hc : 0 < cstar)
    (κ C : ℝ), 0 < κ → κ < 1 → 0 < C →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀),
        sensitivityBound d cstar (regularityConstant d cstar hc) γ κ C →
        ∀ (M : ℕ+) (l : Ioi (0 : ℝ)), ∃ K : ℝ, 0 < K ∧
          ∀ (lam : Ioi (0 : ℝ)), l ≤ lam →
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
            gradientBound ⟨hg, hs.trans hcap⟩ P M lam κ K

/-- Proposition 2.5, integration of the simultaneous gradient estimate
from zero viscosity, with no change in the power. -/
@[expose] def viscosityRateStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ (γ cstar : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
      (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ (M : ℕ+) (lam : Ioi (0 : ℝ)) (κ K : ℝ), 0 < κ → 0 < K →
        gradientBound hg P M lam κ K → resolventBound hg P M lam κ (K / κ)

end SpontaneousStochasticity.UniformRates
