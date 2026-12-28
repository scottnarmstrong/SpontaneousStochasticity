module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
import SpontaneousStochasticity.ABKHomogenization.Size

/-! # The diffusivity factor in the pairing estimate of Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.UniformRates.Summation

open MeasureTheory Set
open scoped ENNReal

/-- Removing the positive weight from the fourth moment leaves a positive
power of the diffusivity, which can be bounded at the outer scale. -/
theorem weighted_moment_le {s L ν w C κ : ℝ} {ρ : ℝ≥0∞}
    (hs : 0 < s) (hL : s ≤ L) (hν : 0 < ν) (hw : 0 < w) (hC : 0 < C) (hκ : κ < 1)
    (h : ENNReal.ofReal w * ρ ≤ ENNReal.ofReal (C * (ν / s) ^ κ)) :
    ENNReal.ofReal s * ρ ≤ ENNReal.ofReal (C / w * L ^ (1 - κ) * ν ^ κ) := by
  have hp := (div_pos hs hw).le
  have hmul := mul_le_mul_right h (ENNReal.ofReal (s / w))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp, div_mul_cancel₀ _ hw.ne',
    ← ENNReal.ofReal_mul hp] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = C / w * s ^ (1 - κ) * ν ^ κ := by
      rw [Real.div_rpow hν.le hs.le, Real.rpow_sub hs, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hL (sub_nonneg.mpr hκ.le))
        (div_pos hC hw).le) (Real.rpow_nonneg hν.le _)

/-- The upper profile comparison is uniform below a fixed scale and up to
viscosity one, even when the cell scale tends to minus infinity. -/
theorem profile_le {cstar γ ν s : ℝ} (hc : 0 < cstar) (hg : 0 < γ)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) {n M : ℤ} (hn : n ≤ M)
    (h : s / Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (n : ℝ))) ≤ 2) :
    s ≤ 2 * Real.sqrt (1 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (M : ℝ))) := by
  have hpow := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num)
    (mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ (M : ℝ) by exact_mod_cast hn)
      (show 0 ≤ 2 * γ by positivity))
  have hsq : ν ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hν.le hν₁ 2
  refine ((div_le_iff₀ (by positivity)).mp h).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hsq
    (mul_le_mul_of_nonneg_left hpow (by positivity)))) (by norm_num)

/-- Proposition 2.5. The sensitivity bound gives the same viscosity power
for the diffusivity times the local pairing moment at every smaller scale. -/
theorem pairing_moment_bound (d : ℕ) {cstar C κ : ℝ} (hc : 0 < cstar) (hC : 0 < C)
    (hκ : κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ Creg : ℝ, sensitivityBound d cstar Creg γ κ C →
      ∀ M : ℤ, ∃ A : ℝ, 0 < A ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ n : ℤ, n ≤ M →
          ENNReal.ofReal (effectiveDiffusivity P hP n ν : ℝ) *
            Pairing.localPairingFourthMoment hP Creg n ν ≤ ENNReal.ofReal (A * ν.1 ^ κ) := by
  obtain ⟨γ₀, hγ₀, _, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hg hs Creg hrate M
  let L := 2 * Real.sqrt (1 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (M : ℝ)))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C / Real.sqrt γ * L ^ (1 - κ), by positivity, ?_⟩
  intro P hP ν hν n hn
  have hub := profile_le hc hg ν.property hν hn (hsize γ hg hs P hP n ν).1.2
  exact weighted_moment_le (effectiveDiffusivity P hP n ν).property hub ν.property
    (Real.sqrt_pos.mpr hg) hC hκ ((le_add_left le_rfl).trans (hrate P hP n ν))

end SpontaneousStochasticity.UniformRates.Summation
