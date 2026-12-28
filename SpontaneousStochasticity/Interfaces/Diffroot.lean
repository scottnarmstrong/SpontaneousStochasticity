module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity

/-! # Source interfaces for Diffroot -/

public section

namespace SpontaneousStochasticity.Interfaces.Diffroot

open Filter MeasureTheory
open scoped Topology

/-- The positive right limit defining `σ̄ₘ(0)`. -/
@[expose] def isInviscidEffectiveDiffusivity {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (s : ℝ) : Prop :=
  0 < s ∧ Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
    (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 s)

/-- Existence and uniqueness of the positive right limit at each cutoff. -/
@[expose] def inviscidEffectiveDiffusivityExistsUniqueStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (m : ℤ), ∃! s : ℝ, isInviscidEffectiveDiffusivity P hP m s

/-- Positive inviscid diffusivity, triadic scaling, size and rate. -/
@[expose] def diffusivityStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, isInviscidEffectiveDiffusivity P hP m (s0 m) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1

end SpontaneousStochasticity.Interfaces.Diffroot
