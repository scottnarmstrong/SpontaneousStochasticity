module

import SpontaneousStochasticity.Proofs.InviscidEffectiveDiffusivity
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity

/-! # Inviscid effective diffusivity -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter MeasureTheory
open scoped Topology

/-- Theorem 1.6: the effective diffusivities have a positive limit at zero viscosity, with exact
scaling in the triadic scale, a bound for its size and a rate of convergence. -/
theorem inviscidEffectiveDiffusivity (d : ℕ) (_hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, 0 < s0 m ∧
              Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
                (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s0 m)) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1 :=
  by exact SpontaneousStochasticity.Proofs.inviscidEffectiveDiffusivity d _hd cstar _hcstar

end SpontaneousStochasticity
