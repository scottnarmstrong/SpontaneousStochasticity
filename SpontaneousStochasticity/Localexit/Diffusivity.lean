module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-! # The unit-scale comparison with the inviscid diffusivity amplitude -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory

/-- At viscosities at most (D), the effective diffusivity at cutoff zero
is between (D/2) and (2D). -/
theorem localexit_effectiveDiffusivity_bounds (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma₀ : ℝ, 0 < gamma₀ ∧ gamma₀ ≤ 1 / 32 ∧
      ∀ {gamma : ℝ} (_hg : 0 < gamma), gamma ≤ gamma₀ →
        ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P),
        ∀ nu : {v : ℝ // 0 < v}, let D := Real.sqrt (cstar / gamma)
          nu.1 ≤ D →
            D / 2 ≤ (effectiveDiffusivity P hP 0 nu : ℝ) ∧
              (effectiveDiffusivity P hP 0 nu : ℝ) ≤ 2 * D := by
  obtain ⟨g₀, C, hg₀, h32, hC, hrel⟩ :=
    ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  obtain ⟨g₁, hg₁, hstep⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := C) (q := 1) (eps := 1 / 4) hC.le (by norm_num) (by norm_num)
  refine ⟨min g₀ g₁, lt_min hg₀ hg₁, (min_le_left _ _).trans h32, ?_⟩
  intro gamma hg hgam P hP nu D hnu
  let s := (effectiveDiffusivity P hP 0 nu : ℝ)
  let V := Real.sqrt (nu.1 ^ 2 + D ^ 2)
  have hs : 0 < s := (effectiveDiffusivity P hP 0 nu).2
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg)
  have hD2 : D ^ 2 = cstar * gamma⁻¹ := by
    rw [show D = Real.sqrt (cstar / gamma) from rfl, Real.sq_sqrt (div_nonneg hcstar.le hg.le),
      div_eq_mul_inv]
  have hquarter : C * Real.sqrt gamma * |Real.log gamma| ≤ 1 / 4 := by
    have hh := hstep gamma hg (hgam.trans (min_le_right _ _))
    have he : Real.rpow |Real.log gamma| 1 = |Real.log gamma| := Real.rpow_one _
    simpa only [he, mul_assoc] using hh
  have hr := (hrel gamma hg (hgam.trans (min_le_left _ _)) P hP).2 0 nu
  have hr' : |s - V| ≤ s / 4 := by
    have hh := hr.trans (mul_le_mul_of_nonneg_right hquarter hs.le)
    simpa only [V, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, hD2,
      show ∀ v : ℝ, 1 / 4 * v = v / 4 by intro; ring] using hh
  have hVs : D ≤ V := by
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hVs' : V ≤ 3 / 2 * D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hnu' := pow_le_pow_left₀ nu.2.le hnu 2
    nlinarith only [hnu', sq_nonneg D]
  have htwo := abs_le.mp hr'
  constructor
  · linarith only [hVs, htwo.1, hs]
  · linarith only [hVs', htwo.2]

end SpontaneousStochasticity.Localexit
