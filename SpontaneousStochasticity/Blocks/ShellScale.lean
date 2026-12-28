module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Size

/-! # Normalizing a shell by the cutoff diffusivity

This is the scale comparison for the fixed cutoff.
-/

public section

namespace SpontaneousStochasticity.Blocks

open MeasureTheory

/-- The effective diffusivity at cutoff `m` controls the normalized amplitude
of every shell `k`, with the threshold independent of the law and viscosity. -/
theorem normalized_shell_scale (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (k m : ℤ),
          (effectiveDiffusivity P hP m nu : ℝ)⁻¹ * (3 : ℝ) ^ (gamma * (k : ℝ)) ≤
            2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * ((k - m : ℤ) : ℝ)) := by
  obtain ⟨gamma0, hgamma0, hgamma032, hsize⟩ :=
    ABKHomogenization.effectiveDiffusivity_size d cstar hcstar
  refine ⟨gamma0, hgamma0, hgamma032, ?_⟩
  intro gamma hgamma hsmall P hP nu k m
  have hsigma := (effectiveDiffusivity P hP m nu).2
  have hlower := (hsize gamma hgamma hsmall P hP m nu).2.2.1
  have hroot : Real.sqrt (gamma / cstar) * Real.sqrt (cstar / gamma) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hgamma.le hcstar.le)]
    rw [show gamma / cstar * (cstar / gamma) = 1 by
      field_simp [hcstar.ne', hgamma.ne'], Real.sqrt_one]
  have hpow :
      (3 : ℝ) ^ (gamma * ((k - m : ℤ) : ℝ)) * (3 : ℝ) ^ (gamma * (m : ℝ)) =
        (3 : ℝ) ^ (gamma * (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    ring
  rw [mul_comm (effectiveDiffusivity P hP m nu : ℝ)⁻¹, ← div_eq_mul_inv, div_le_iff₀ hsigma]
  calc
    (3 : ℝ) ^ (gamma * (k : ℝ)) =
        (2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * ((k - m : ℤ) : ℝ))) *
          (1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) := by
      rw [← hpow, show
        (2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * ((k - m : ℤ) : ℝ))) *
            (1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) =
          (Real.sqrt (gamma / cstar) * Real.sqrt (cstar / gamma)) *
            ((3 : ℝ) ^ (gamma * ((k - m : ℤ) : ℝ)) * (3 : ℝ) ^ (gamma * (m : ℝ))) by ring,
        hroot, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

end SpontaneousStochasticity.Blocks
