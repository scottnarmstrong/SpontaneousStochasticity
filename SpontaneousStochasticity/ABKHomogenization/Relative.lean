module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-! # Relative error of the canonical diffusivity

The unconditional ABK induction bounds estimate the annealed-limit scalar.
The threshold can be chosen uniformly in the shell law, scale, and viscosity.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Section3 MeasureTheory SpontaneousStochasticity.CoarseObservables

/-- The relative approximation by the explicit viscous profile, with a threshold
small enough to convert the relative error into size and ratio bounds. -/
theorem effectiveDiffusivity_relative (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          C * Real.sqrt gamma * |Real.log gamma| ≤ 1 / 3 ∧
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            |(effectiveDiffusivity P hP m nu : ℝ) -
              Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
                (3 : ℝ) ^ (2 * gamma * (m : ℝ)))| ≤
              C * Real.sqrt gamma * |Real.log gamma| * (effectiveDiffusivity P hP m nu : ℝ) := by
  obtain ⟨Cabk, hCabk, habk⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let C := Cabk * cstar⁻¹ ^ 2
  have hC : 0 < C := mul_pos hCabk (pow_pos (inv_pos.mpr hcstar) 2)
  obtain ⟨eta0, heta0, heta⟩ :=
    Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
      (K := C) (q := 1) (eps := 1 / 3) hC.le (by norm_num) (by norm_num)
  let threshold := Cabk⁻¹ ^ 10 * cstar ^ 10
  have hthreshold : 0 < threshold := mul_pos (pow_pos (inv_pos.mpr hCabk) 10) (pow_pos hcstar 10)
  refine ⟨min (1 / 32) (min eta0 threshold), C,
    lt_min (by norm_num) (lt_min heta0 hthreshold), min_le_left _ _, hC, ?_⟩
  intro gamma hgamma hgamma0 P hP
  have hgamma' := hgamma0.trans (min_le_right _ _)
  constructor
  · have h := heta gamma hgamma (hgamma'.trans (min_le_left _ _))
    change C * (Real.sqrt gamma * |Real.log gamma| ^ (1 : ℝ)) ≤ 1 / 3 at h
    simpa only [Real.rpow_one, mul_assoc] using h
  · intro m nu
    let M := cutoffABKModel P hP nu
    have hc : Disorder.cstar M = cstar := cutoffABKModel_cstar P hP nu
    have hw : M.gamma ≤ Cabk⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
      rw [hc]
      exact hgamma'.trans (min_le_right _ _)
    have h := (habk M hw).2 m
    rw [hc] at h
    rw [effectiveDiffusivity_eq_sigmaBar P hP m nu]
    exact h

end SpontaneousStochasticity.ABKHomogenization
