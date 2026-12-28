module

public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Mathlib.Tactic.Linarith

/-! # Comparison of effective diffusivities across fixed cutoffs -/

public section

namespace SpontaneousStochasticity.Composite

open MeasureTheory

private theorem cutoff_profile_compare {ν a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    Real.sqrt (ν ^ 2 + a) ≤ Real.sqrt (ν ^ 2 + t ^ 2 * a) ∧
      Real.sqrt (ν ^ 2 + t ^ 2 * a) ≤ t * Real.sqrt (ν ^ 2 + a) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht2 : 1 ≤ t ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2
  have hmul {x : ℝ} (hx : 0 ≤ x) : x ≤ t ^ 2 * x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht2 hx
  refine ⟨Real.sqrt_le_sqrt (add_le_add_right (hmul ha) _), ?_⟩
  have h := add_le_add_left (hmul (sq_nonneg ν)) (t ^ 2 * a)
  rw [← mul_add] at h
  calc
    Real.sqrt (ν ^ 2 + t ^ 2 * a) ≤ Real.sqrt (t ^ 2 * (ν ^ 2 + a)) :=
      Real.sqrt_le_sqrt h
    _ = t * Real.sqrt (ν ^ 2 + a) := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]

private theorem cutoff_bounds_of_relative {s v η : ℝ} (hs : 0 ≤ s)
    (hη : η ≤ 1 / 4) (h : |s - v| ≤ η * s) :
    3 / 4 * s ≤ v ∧ v ≤ 5 / 4 * s := by
  have h' := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hη hs))
  exact ⟨by linarith only [h'.2], by linarith only [h'.1]⟩

/-- Fixed-cutoff comparison, uniform in the viscosity, base cutoff and offset. -/
theorem cutoff_effectiveDiffusivity_comparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (l : ℕ),
          (3 / 5 : ℝ) * (effectiveDiffusivity P hP m ν : ℝ) ≤
            (effectiveDiffusivity P hP (m + (l : ℤ)) ν : ℝ) ∧
          (effectiveDiffusivity P hP (m + (l : ℤ)) ν : ℝ) ≤
            (5 / 3 : ℝ) * (3 : ℝ) ^ (γ * (l : ℝ)) * (effectiveDiffusivity P hP m ν : ℝ) := by
  obtain ⟨g₁, C, hg₁, hg₁le, hC, hrel⟩ :=
    ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  obtain ⟨g₂, hg₂, hsmall⟩ :=
    Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
      (K := C) (q := 1) (eps := 1 / 4) hC.le (by norm_num) (by norm_num)
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁le, ?_⟩
  intro γ hγ hγle P hP m ν l
  obtain ⟨_, hrel⟩ := hrel γ hγ (hγle.trans (min_le_left _ _)) P hP
  have hη := hsmall γ hγ (hγle.trans (min_le_right _ _))
  change C * (Real.sqrt γ * |Real.log γ| ^ (1 : ℝ)) ≤ 1 / 4 at hη
  rw [Real.rpow_one, ← mul_assoc] at hη
  let a := cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))
  let t := (3 : ℝ) ^ (γ * (l : ℝ))
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hcstar.le (inv_nonneg.mpr hγ.le))
    (Real.rpow_nonneg (by norm_num) _)
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le (Nat.cast_nonneg _))
  have hshift :
      cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * ((m + (l : ℤ) : ℤ) : ℝ)) = t ^ 2 * a := by
    dsimp only [t, a]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast
    rw [show 2 * γ * ((m : ℝ) + (l : ℝ)) =
      2 * γ * (m : ℝ) + γ * (l : ℝ) * 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    ring
  obtain ⟨hmlo, hmhi⟩ :=
    cutoff_bounds_of_relative (effectiveDiffusivity P hP m ν).2.le hη (hrel m ν)
  obtain ⟨hnlo, hnhi⟩ := cutoff_bounds_of_relative
    (effectiveDiffusivity P hP (m + (l : ℤ)) ν).2.le hη (hrel (m + (l : ℤ)) ν)
  rw [hshift] at hnlo hnhi
  change _ ≤ Real.sqrt (ν.1 ^ 2 + a) at hmlo
  change Real.sqrt (ν.1 ^ 2 + a) ≤ _ at hmhi
  obtain ⟨hlo, hhi⟩ := cutoff_profile_compare (ν := ν.1) ha ht
  constructor
  · linarith only [hmlo, hnhi, hlo]
  · have htm := mul_le_mul_of_nonneg_left hmhi (zero_le_one.trans ht)
    change _ ≤ (5 / 3 : ℝ) * t * _
    linarith only [hnlo, hhi, htm]

end SpontaneousStochasticity.Composite
