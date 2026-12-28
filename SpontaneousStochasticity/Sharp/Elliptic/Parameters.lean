module

public import SpontaneousStochasticity.Sharp.Elliptic.Event
import Mathlib.Analysis.Complex.Exponential

/-! # Small-disorder estimates on a logarithmic cube -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization Set Gauss Filter
open scoped Topology

noncomputable section

/-- The comparison error at a moment order proportional to the logarithmic scale. -/
@[expose] def eta (γ : ℝ) : ℝ := Real.sqrt γ * gaussianLogScale γ ^ 3 * Real.sqrt (gaussianLogScale γ)

/-- At moment order ten times the logarithmic scale the error has a fixed multiple of this size. -/
theorem errorScale_ten (γ : ℝ) (hγ : 0 < γ) :
    errorScale γ (10 * gaussianLogScale γ) = Real.sqrt 11 * eta γ := by
  have hℓ := gaussianLogScale_pos γ
  rw [errorScale, show 10 * gaussianLogScale γ + gaussianLogScale γ = 11 * gaussianLogScale γ by ring,
    Real.sqrt_mul hγ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11), eta]
  ring

/-- The smaller relative-profile error fits within the comparison moment scale. -/
theorem sqrt_mul_log_le_eta (γ : ℝ) (hγ : 0 < γ) : Real.sqrt γ * gaussianLogScale γ ≤ eta γ := by
  have hℓ := gaussianLogScale_ge_one γ
  have hs : 1 ≤ Real.sqrt (gaussianLogScale γ) := Real.le_sqrt_of_sq_le (by simpa using hℓ)
  unfold eta
  calc
    _ ≤ Real.sqrt γ * gaussianLogScale γ ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      nlinarith [mul_nonneg (show 0 ≤ gaussianLogScale γ - 1 by linarith) (sq_nonneg (gaussianLogScale γ))]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hs

/-- A single threshold enforces the moment range, the relative coefficient
smallness, and the amplitude condition needed by the wave comparison. -/
theorem logarithmic_threshold (B H : ℝ) (hB : 0 < B) (_hH : 0 < H) :
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)), ∀ γ : ℝ, 0 < γ → γ ≤ g₀.1 →
      6 * γ * gaussianLogScale γ ≤ 1 / 2 ∧
      B * Real.sqrt γ * gaussianLogScale γ ≤ 1 ∧
      10 * gaussianLogScale γ ≤ B⁻¹ * γ⁻¹ * (gaussianLogScale γ)⁻¹ ∧
      9 * H * eta γ * gaussianLogScale γ ^ 2 ≤ 1 := by
  have h1 : Tendsto (fun γ : ℝ => γ * gaussianLogScale γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using gaussian_rpow_logScale_tendsto_zero (a := 1) (b := 1) (by norm_num) (by norm_num)
  have h2 : Tendsto (fun γ : ℝ => Real.sqrt γ * gaussianLogScale γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_one] using gaussian_rpow_logScale_tendsto_zero
      (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have h3 : Tendsto (fun γ : ℝ => γ * gaussianLogScale γ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using gaussian_rpow_logScale_tendsto_zero
      (a := 1) (b := (2 : ℕ)) (by norm_num) (by norm_num)
  have h4 : Tendsto (fun γ : ℝ => eta γ * gaussianLogScale γ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply (gaussian_rpow_logScale_tendsto_zero (a := 1 / 2) (b := 11 / 2) (by norm_num) (by norm_num)).congr
    intro γ
    unfold eta
    rw [← Real.sqrt_eq_rpow, show (11 / 2 : ℝ) = (3 : ℕ) + 1 / 2 + (2 : ℕ) by norm_num,
      Real.rpow_add (gaussianLogScale_pos γ), Real.rpow_add (gaussianLogScale_pos γ), Real.rpow_natCast,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  have h1' := (h1.const_mul 6)
  have h2' := (h2.const_mul B)
  have h3' := (h3.const_mul (10 * B))
  have h4' := (h4.const_mul (9 * H))
  simp only [mul_zero] at h1' h2' h3' h4'
  obtain ⟨g₀, hg₀, hg₀32, hth⟩ := gaussian_exists_gamma_threshold
    ((h1'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((h2'.eventually_lt_const zero_lt_one).and
        ((h3'.eventually_lt_const zero_lt_one).and (h4'.eventually_lt_const zero_lt_one))))
  refine ⟨⟨g₀, hg₀, hg₀32⟩, ?_⟩
  intro γ hg hsmall
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hth γ hg hsmall
  refine ⟨by linarith, by simpa only [mul_assoc] using h₂.le, ?_, by linarith⟩
  have hℓ := gaussianLogScale_pos γ
  rw [← mul_inv, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
  nlinarith

private theorem exp_le_one_add_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]

/-- On a logarithmic cube, the profile differs from the viscosity-free
coefficient by a relative error of order the disorder times its logarithm. -/
theorem profile_ratio (cstar γ : ℝ) (hcs : 0 < cstar) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (hsmall : 6 * γ * gaussianLogScale γ ≤ 1 / 2) (m : ℤ) (ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ 1)
    (hl : gaussianLogScale γ ≤ (3 : ℝ) ^ m) (hl' : (3 : ℝ) ^ m < 3 * gaussianLogScale γ) :
    let D := Real.sqrt (cstar / γ)
    let profile := Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * Real.rpow 3 (2 * γ * m))
    1 ≤ profile / D ∧ profile / D - 1 ≤ (cstar⁻¹ + 12) * γ * gaussianLogScale γ := by
  intro D profile
  let l := (3 : ℝ) ^ m
  let ℓ := gaussianLogScale γ
  have hℓ := gaussianLogScale_ge_one γ
  have hl₁ : 1 ≤ l := hℓ.trans hl
  have hl₀ : 0 < l := by linarith
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcs hg.1)
  have hD2 : D ^ 2 = cstar / γ := Real.sq_sqrt (div_nonneg hcs.le hg.1.le)
  have hlog0 : 0 ≤ Real.log l := Real.log_nonneg hl₁
  have hlog : Real.log l ≤ 3 * ℓ := by linarith [Real.log_le_sub_one_of_pos hl₀]
  have hγ₀ := hg.1
  have hℓ₀ : 0 < ℓ := gaussianLogScale_pos γ
  have hexp : 0 ≤ 2 * γ * Real.log l := by positivity
  have hexp' : 2 * γ * Real.log l ≤ 1 / 2 := by
    exact (by nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * γ by linarith)] :
      2 * γ * Real.log l ≤ 6 * γ * ℓ).trans hsmall
  have hrpow : Real.rpow 3 (2 * γ * m) = Real.exp (2 * γ * Real.log l) := by
    change (3 : ℝ) ^ (2 * γ * (m : ℝ)) = _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp [l]
    rw [Real.log_zpow]
    congr 1
    ring
  have hpowlo : 1 ≤ Real.rpow 3 (2 * γ * m) := by rw [hrpow]; exact Real.one_le_exp hexp
  have hpowhi : Real.rpow 3 (2 * γ * m) ≤ 1 + 12 * γ * ℓ := by
    rw [hrpow]
    exact (exp_le_one_add_two hexp hexp').trans (by nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * γ by linarith)])
  have hν0 : 0 < ν.1 := ν.2
  have hprof2 : profile ^ 2 = ν.1 ^ 2 + cstar * γ⁻¹ * Real.rpow 3 (2 * γ * m) := by
    apply Real.sq_sqrt
    positivity
  have hp0 : 0 ≤ profile := Real.sqrt_nonneg _
  have hr2 : (profile / D) ^ 2 = ν.1 ^ 2 * (γ / cstar) + Real.rpow 3 (2 * γ * m) := by
    rw [div_pow, hD2, hprof2]
    field_simp
  have hr0 : 0 ≤ profile / D := div_nonneg hp0 hD.le
  have hr1 : 1 ≤ profile / D := by
    have h := mul_nonneg (sq_nonneg ν.1) (div_nonneg hg.1.le hcs.le)
    nlinarith [hr2, hpowlo]
  refine ⟨hr1, ?_⟩
  have hν2 : ν.1 ^ 2 ≤ 1 := by nlinarith
  have hνb : ν.1 ^ 2 * (γ / cstar) ≤ cstar⁻¹ * γ * ℓ := by
    calc
      _ ≤ 1 * (γ / cstar) := mul_le_mul_of_nonneg_right hν2 (div_nonneg hg.1.le hcs.le)
      _ = cstar⁻¹ * γ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hℓ
  have hrhi : (profile / D) ^ 2 ≤ 1 + (cstar⁻¹ + 12) * γ * ℓ := by rw [hr2]; linarith
  nlinarith [mul_nonneg (show 0 ≤ profile / D - 1 by linarith) (show 0 ≤ profile / D by positivity)]

/-- Combining the deterministic profile and homogenized coefficient bounds
gives a relative comparison with the viscosity-free coefficient. -/
theorem diffusivity_ratio {D p s γ B L : ℝ} (hD : 0 < D) (hs : 0 < s) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hp : 1 ≤ p / D)
    (hprofile : p / D - 1 ≤ L * γ * gaussianLogScale γ)
    (hrel : |s - p| ≤ B * Real.sqrt γ * gaussianLogScale γ * s)
    (hsmall : B * Real.sqrt γ * gaussianLogScale γ ≤ 1) :
    D / s ≤ 2 ∧ |D / s - 1| ≤ (B + 2 * L) * eta γ := by
  have hpD : D ≤ p := by simpa using (le_div_iff₀ hD).mp hp
  have hrel' : |p / s - 1| ≤ B * Real.sqrt γ * gaussianLogScale γ := by
    rw [← div_self hs.ne', ← sub_div, abs_div, abs_of_nonneg hs.le]
    exact (div_le_iff₀ hs).mpr (by simpa only [abs_sub_comm] using hrel)
  have hratio : D / s ≤ 2 := by
    have hps : p / s ≤ 2 := by linarith [(abs_le.mp hrel').2]
    exact (div_le_div_of_nonneg_right hpD hs.le).trans hps
  refine ⟨hratio, ?_⟩
  have hpd : 0 ≤ p / D - 1 := by linarith
  have he : D / s - p / s = -(D / s) * (p / D - 1) := by field_simp; ring
  have hγsqrt : γ ≤ Real.sqrt γ := by
    have hh := Real.sq_sqrt hγ.1.le
    nlinarith [Real.sqrt_nonneg γ]
  have hell := gaussianLogScale_pos γ
  calc
    _ = |(D / s - p / s) + (p / s - 1)| := by congr 1; ring
    _ ≤ |D / s - p / s| + |p / s - 1| := abs_add_le _ _
    _ ≤ 2 * (L * γ * gaussianLogScale γ) + B * Real.sqrt γ * gaussianLogScale γ := by
      rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hD.le hs.le), abs_of_nonneg hpd]
      exact add_le_add (mul_le_mul hratio hprofile hpd (by norm_num)) hrel'
    _ ≤ (B + 2 * L) * (Real.sqrt γ * gaussianLogScale γ) := by
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγsqrt hL) hell.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_mul_log_le_eta γ hγ.1) (by positivity)

end

end SpontaneousStochasticity.Sharp.Elliptic
