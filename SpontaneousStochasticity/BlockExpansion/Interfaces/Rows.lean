module

public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Compare.Variance

/-! # Diffusivity, its viscosity derivative and local pairings across a block -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Interfaces.Common Interfaces.Contract
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The diffusivity as a function on the positive half-line, extended as in the sensitivity. -/
noncomputable def viscosityProfile (hP : ShellLaw d γ cstar P) (m : ℤ) (v : ℝ) : ℝ :=
  if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0

/-- The signed sensitivity before division by the diffusivity. -/
noncomputable def signedDerivative (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : Set.Ioi (0 : ℝ)) : ℝ :=
  ν.1 * derivWithin (viscosityProfile hP m) (Set.Ioi 0) ν.1

/-- Proposition 5.1. The energy of the projected new shells is independent of the unit
slope. It gives the gain in diffusivity and the loss in the signed viscosity derivative. -/
def addingShellsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), 1 ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      let n := m + h
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let μ := Compare.comparisonVariance P hP ν m h 0
      let ρ := Pairing.localPairingFourthMoment hP R m ν
      (∀ (e : Vec d) (he : Book.Ch02.vecNorm e = 1),
        ‖Compare.comparisonProjection P (Compare.comparisonUpperForcing hP ν m h 0 e he)‖ ^ 2 = μ) ∧
      DifferentiableAt ℝ (viscosityProfile hP m) ν.1 ∧
      DifferentiableAt ℝ (viscosityProfile hP n) ν.1 ∧
      ρ < ∞ ∧
      |(effectiveDiffusivity P hP n ν : ℝ) - (1 + μ) * s| ≤ C * γ * Real.sqrt h * s ∧
      |signedDerivative hP n ν - (1 - μ) * signedDerivative hP m ν| ≤
        C * γ * Real.sqrt h * s * ρ.toReal

/-- Proposition 5.3. Above every sufficiently wide block the fourth moment norm
is bounded by the initial sensitivity and a quarter of the initial norm. -/
def localBlockStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ (A : ℝ) (h₀ : ℤ) (γ₀ : ℝ), 1 ≤ A ∧ 1 ≤ h₀ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), h₀ ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      let ρ := fun j => Pairing.localPairingFourthMoment hP R j ν
      ρ m < ∞ ∧ ρ (m + h) < ∞ ∧
        (ρ (m + h)).toReal ≤ A * cutoffSensitivity P hP m ν + (ρ m).toReal / 4

end SpontaneousStochasticity.BlockExpansion
