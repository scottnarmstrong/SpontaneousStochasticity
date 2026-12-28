module

public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import Mathlib.Tactic.Linarith

/-! # Size of the effective diffusivity

Convert the relative bound at the common smallness threshold into the
absolute and cross-scale ratios of Section 3.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open MeasureTheory

private theorem inviscid_amplitude_sq (gamma cstar : ℝ) (hgamma : 0 < gamma)
    (hcstar : 0 < cstar) (m : ℤ) :
    (Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) ^ 2 =
      cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ)) := by
  have hexp : gamma * (m : ℝ) * (2 : ℕ) = 2 * gamma * (m : ℝ) := by
    push_cast
    ring
  rw [mul_pow, Real.sq_sqrt (div_nonneg hcstar.le hgamma.le), div_eq_mul_inv,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ 2, hexp]

private theorem size_bounds_of_relative {sigma profile eta : ℝ} (hsigma : 0 < sigma)
    (heta : eta ≤ 1 / 3) (h : |sigma - profile| ≤ eta * sigma) :
    (3 / 4) * profile ≤ sigma ∧ sigma ≤ (3 / 2) * profile := by
  have he := mul_le_mul_of_nonneg_right heta hsigma.le
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [he, hl, hu]

private theorem viscous_profile_compare {nu a b t : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (ht : 1 ≤ t) (hba : b ≤ t * a) :
    Real.sqrt (nu ^ 2 + a ^ 2) ≤ Real.sqrt (nu ^ 2 + b ^ 2) ∧
      Real.sqrt (nu ^ 2 + b ^ 2) ≤ t * Real.sqrt (nu ^ 2 + a ^ 2) := by
  have hb : 0 ≤ b := ha.trans hab
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsq := pow_le_pow_left₀ ha hab 2
  have ht2 : 1 ≤ t ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2
  refine ⟨Real.sqrt_le_sqrt (add_le_add_right hsq _), ?_⟩
  have hnu : nu ^ 2 ≤ t ^ 2 * nu ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht2 (sq_nonneg nu)
  have hb2 := pow_le_pow_left₀ hb hba 2
  have hsum : nu ^ 2 + b ^ 2 ≤ t ^ 2 * (nu ^ 2 + a ^ 2) := by
    rw [mul_add]
    exact add_le_add hnu (by simpa only [mul_pow] using hb2)
  calc
    Real.sqrt (nu ^ 2 + b ^ 2) ≤ Real.sqrt (t ^ 2 * (nu ^ 2 + a ^ 2)) :=
      Real.sqrt_le_sqrt hsum
    _ = t * Real.sqrt (nu ^ 2 + a ^ 2) := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]

/-- The profile and cross-scale ratios, including the sharper upper bound above
the first active scale. The threshold is chosen before the shell law and viscosity. -/
theorem effectiveDiffusivity_size (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let D : {v : ℝ // 0 < v} := ⟨Real.sqrt (cstar / gamma),
              Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
            let sigma := (effectiveDiffusivity P hP m nu : ℝ)
            let profile := Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
              (3 : ℝ) ^ (2 * gamma * (m : ℝ)))
            (1 / 2 ≤ sigma / profile ∧ sigma / profile ≤ 2) ∧
              (∀ j : ℤ, j ≤ m →
                1 / 2 ≤ sigma / (effectiveDiffusivity P hP j nu : ℝ) ∧
                  sigma / (effectiveDiffusivity P hP j nu : ℝ) ≤
                    2 * (3 : ℝ) ^ (gamma * ((m - j : ℤ) : ℝ))) ∧
              (1 / 2) * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ sigma ∧
              (activeScale D ⟨gamma, hgamma⟩ nu ≤ m →
                sigma ≤ 2 * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ))) := by
  obtain ⟨g0, C, hg0, hg032, _, hrelative⟩ := effectiveDiffusivity_relative d cstar hcstar
  refine ⟨g0, hg0, hg032, ?_⟩
  intro gamma hgamma hgamma0 P hP m nu D sigma profile
  obtain ⟨heta, hrelative'⟩ := hrelative gamma hgamma hgamma0 P hP
  let A (j : ℤ) := D.1 * (3 : ℝ) ^ (gamma * (j : ℝ))
  let V (j : ℤ) := Real.sqrt (nu.1 ^ 2 + A j ^ 2)
  have hA (j : ℤ) : 0 < A j := mul_pos D.2 (Real.rpow_pos_of_pos (by norm_num) _)
  have hV (j : ℤ) : 0 < V j := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
    (pow_pos nu.2 2) (sq_nonneg _))
  have hform (j : ℤ) : V j = Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
      (3 : ℝ) ^ (2 * gamma * (j : ℝ))) := by
    dsimp only [V, A, D]
    rw [inviscid_amplitude_sq _ _ hgamma hcstar]
  have hbounds (j : ℤ) :
      3 / 4 * V j ≤ (effectiveDiffusivity P hP j nu : ℝ) ∧
        (effectiveDiffusivity P hP j nu : ℝ) ≤ 3 / 2 * V j := by
    rw [hform]
    exact size_bounds_of_relative (effectiveDiffusivity P hP j nu).2 heta (hrelative' j nu)
  have hmlo : 3 / 4 * V m ≤ sigma := (hbounds m).1
  have hmhi : sigma ≤ 3 / 2 * V m := (hbounds m).2
  change (1 / 2 ≤ sigma / profile ∧ sigma / profile ≤ 2) ∧ _ ∧
    1 / 2 * D.1 * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ sigma ∧ _
  have hprofile : profile = V m := (hform m).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hprofile, le_div_iff₀ (hV m), div_le_iff₀ (hV m)]
    have := (hV m).le
    constructor <;> linarith only [hmlo, hmhi, this]
  · intro j hj
    let t := (3 : ℝ) ^ (gamma * ((m - j : ℤ) : ℝ))
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have ht : 1 ≤ t := by
      dsimp only [t]
      rw [← Real.rpow_zero (3 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_nonneg hgamma.le (by exact_mod_cast sub_nonneg.mpr hj))
    have haj : A j ≤ A m := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hj' hgamma.le)) D.2.le
    have he : A m = t * A j := by
      dsimp only [A, t]
      rw [mul_comm _ (D.1 * _), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      push_cast
      congr 2
      ring
    obtain ⟨hvlo, hvhi⟩ := viscous_profile_compare (nu := nu.1) (hA j).le haj ht he.le
    obtain ⟨hjlo, hjhi⟩ := hbounds j
    rw [le_div_iff₀ (effectiveDiffusivity P hP j nu).2,
      div_le_iff₀ (effectiveDiffusivity P hP j nu).2]
    constructor
    · linarith only [hvlo, hjhi, hmlo]
    · have h := mul_le_mul_of_nonneg_left hjlo (zero_le_one.trans ht)
      change sigma ≤ (2 * t) * (effectiveDiffusivity P hP j nu : ℝ)
      linarith only [hvhi, hmhi, h]
  · have hlo : A m ≤ V m := by
      rw [← Real.sqrt_sq (hA m).le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have ha := (hA m).le
    rw [mul_assoc]
    linarith only [hlo, hmlo, ha]
  · intro hm
    have hnu : 4 * nu.1 ≤ A m := (activeScale_le_iff D ⟨gamma, hgamma⟩ nu m).mp hm
    have hnu2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) nu.2.le) hnu 2
    have hhi : V m ≤ (4 / 3) * A m := by
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (hA m).le)]
      apply Real.sqrt_le_sqrt
      have ha := sq_nonneg (A m)
      linarith only [hnu2, ha]
    rw [mul_assoc]
    change sigma ≤ 2 * A m
    linarith only [hhi, hmhi]

end SpontaneousStochasticity.ABKHomogenization
