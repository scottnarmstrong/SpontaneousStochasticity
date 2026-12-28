module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
public import SpontaneousStochasticity.Sharp.Elliptic.Parameters
import SpontaneousStochasticity.Sharp.Dyadic.Profile
import SpontaneousStochasticity.ABKHomogenization.Homogenization

/-! # Terminal diffusive cubes and comparison of the two diffusivities -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization MeasureTheory Set Gauss Viscous Sharp Sharp.Elliptic
open scoped ENNReal NNReal

variable {d : ℕ} {γ c A : ℝ}

open Filter
open scoped Topology

theorem eta_pos (hγ : 0 < γ) : 0 < eta γ := by
  have h := gaussianLogScale_pos γ
  unfold eta
  positivity

private theorem scale_threshold (c A L : ℝ) :
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ g.1 →
      let ℓ := gaussianLogScale γ
      c⁻¹ ≤ ℓ ∧ 81 * A * Real.sqrt ℓ < 3 * ℓ ∧
      γ * ℓ ≤ 1/20 ∧ L * Real.sqrt γ * ℓ ≤ 1 := by
  have ht : Tendsto (fun γ : ℝ => γ * gaussianLogScale γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using
      gaussian_rpow_logScale_tendsto_zero (a := 1) (b := 1) (by norm_num) (by norm_num)
  have ht' : Tendsto (fun γ : ℝ => Real.sqrt γ * gaussianLogScale γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_one] using
      gaussian_rpow_logScale_tendsto_zero (a := 1/2) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨g, hg, hg', h⟩ := gaussian_exists_gamma_threshold
    ((gaussian_logScale_tendsto_atTop.eventually_ge_atTop c⁻¹).and
      ((gaussian_logScale_tendsto_atTop.eventually_gt_atTop ((27*A)^2)).and
      ((ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/20)).and
        ((ht'.const_mul L).eventually_lt_const (by simp : L * 0 < 1)))))
  refine ⟨⟨g, hg, hg'⟩, ?_⟩
  intro γ hγ hsmall ℓ
  obtain ⟨hc, hA, ht₀, hL⟩ := h γ hγ hsmall
  have hℓ : 0 < ℓ := gaussianLogScale_pos γ
  have hs : 27 * A < Real.sqrt ℓ := Real.lt_sqrt_of_sq_lt hA
  refine ⟨hc, ?_, ht₀.le, by simpa only [mul_assoc] using hL.le⟩
  nlinarith only [Real.sq_sqrt hℓ.le, mul_lt_mul_of_pos_right hs (Real.sqrt_pos.mpr hℓ)]

private theorem side_range {R t : ℝ} (hγ : 0 < γ ∧ γ ≤ 1/32)
    (ht : 0 < t) (hA : 1 ≤ A) (hR : Interfaces.Gauss.isGaussianTimeScale R 0)
    (hbig : 81 * A * Real.sqrt (gaussianLogScale γ) < 3 * gaussianLogScale γ)
    (hsmall : γ * gaussianLogScale γ ≤ 1/20) {m : ℤ}
    (hm : diffusiveSide γ A (R^2/t) t m) :
    let l := (3 : ℝ)^m
    1 ≤ l ∧ l ≤ 81 * A * Real.sqrt (gaussianLogScale γ) ∧
      γ ≤ l / R ∧ l / R ≤ γ⁻¹ := by
  intro l
  let ℓ := gaussianLogScale γ
  have hℓ : 1 ≤ ℓ := gaussianLogScale_ge_one γ
  have hr : 1 ≤ R := by simpa using hR.1
  have hr' : R < 3 := by simpa using hR.2
  have hr₀ := zero_lt_one.trans_le hr
  have h₀ : 1 ≤ A * Real.sqrt ℓ := one_le_mul_of_one_le_of_one_le hA (Real.one_le_sqrt.mpr hℓ)
  have he : (3 : ℝ)^(m-2) = l / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [l]
  unfold diffusiveSide at hm
  rw [div_mul_cancel₀ _ ht.ne', Real.sqrt_sq hr₀.le, he] at hm
  have hrle : R ≤ l := by
    have := (le_mul_of_one_le_left hr₀.le h₀).trans hm.1
    linarith
  have hl : l ≤ 81 * A * Real.sqrt ℓ := by
    have h := mul_le_mul_of_nonneg_left hr'.le
      (show 0 ≤ A * Real.sqrt ℓ by linarith)
    linarith only [hm.2, h]
  refine ⟨hr.trans hrle, hl, (show γ ≤ 1 by linarith [hγ.2]).trans
    ((one_le_div hr₀).mpr hrle), ?_⟩
  refine (div_le_self (hr₀.le.trans hrle) hr).trans ((hl.trans hbig.le).trans ?_)
  rw [← one_div, le_div_iff₀ hγ.1]
  linarith only [hsmall]

private theorem ratio_bound {a p s L : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    (hp : 0 < p) (hs : 0 < s) (hL : 0 < L)
    (hsmall : L * Real.sqrt γ * gaussianLogScale γ ≤ 1)
    (he : |a / p - 1| ≤ 10 * (γ * gaussianLogScale γ))
    (hrel : |s - p| ≤ L * Real.sqrt γ * |Real.log γ| * s) :
    |a / s - 1| ≤ (L + 20) * eta γ := by
  have hlog : |Real.log γ| ≤ gaussianLogScale γ := by unfold gaussianLogScale; linarith
  have hb : |p / s - 1| ≤ L * Real.sqrt γ * gaussianLogScale γ := by
    rw [← div_self hs.ne', ← sub_div, abs_div, abs_of_pos hs, abs_sub_comm, div_le_iff₀ hs]
    exact hrel.trans (by gcongr)
  have hps : p / s ≤ 2 := by linarith only [(abs_le.mp hb).2, hsmall]
  have hγ : γ ≤ Real.sqrt γ := by
    nlinarith [Real.sq_sqrt hg.1.le, Real.sqrt_nonneg γ, hg.1, hg.2]
  have hℓ := gaussianLogScale_pos γ
  calc
    _ = |(a / p - 1) * (p / s) + (p / s - 1)| := by congr 1; field_simp; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 10 * (Real.sqrt γ * gaussianLogScale γ) * 2 +
        L * Real.sqrt γ * gaussianLogScale γ := by
      rw [abs_mul, abs_of_pos (div_pos hp hs)]
      exact add_le_add (mul_le_mul (he.trans (by gcongr)) hps (by positivity) (by positivity)) hb
    _ = (L + 20) * (Real.sqrt γ * gaussianLogScale γ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_mul_log_le_eta γ hg.1) (by positivity)

/-- At the terminal time the cube side is of order the square root of
the logarithm. Its effective coefficient is close to the spreading diffusivity. -/
theorem terminal_scale (d : ℕ) (c : ℝ) (hc : 0 < c) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (L : ℝ), 0 < L ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32), γ ≤ g.1 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P)
      (t : ℝ≥0), 0 < t →
      let R := inviscidSpreadingLength hg hc t
      Interfaces.Gauss.isGaussianTimeScale R 0 →
      let a := R^2 / (t : ℝ)
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ m : ℤ, diffusiveSide γ A a t m →
        let l := (3 : ℝ)^m
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        0 < a ∧ 1 ≤ l ∧ l ≤ 81 * A * Real.sqrt (gaussianLogScale γ) ∧
          l < 3 * gaussianLogScale γ ∧ |a / s - 1| ≤ L * eta γ := by
  obtain ⟨g, L, hg₀, hg', hL, hh⟩ := ABKHomogenization.homogenization_at_every_scale d c hc
  obtain ⟨g', hscale⟩ := scale_threshold c A L
  refine ⟨⟨min g g'.1, lt_min hg₀ g'.2.1, (min_le_left _ _).trans hg'⟩, L + 20,
    by positivity, ?_⟩
  intro γ hg hsmall P hP t ht R hR a ν hν m hm l s
  obtain ⟨hl, hb, htiny, hmom⟩ := hscale γ hg.1 (hsmall.trans (min_le_right _ _))
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨hl₁, hl₂, hx, hy⟩ := side_range hg ht₀ hA hR hb htiny hm
  obtain ⟨hr, he, hv⟩ := Dyadic.spreading hg hc ht 0 hR (ν := ν.1) (by simpa using hν)
  have ha : a = Real.sqrt (c / γ) * R ^ γ := (div_eq_iff ht₀.ne').mpr he.symm
  refine ⟨div_pos (sq_pos_of_pos hr) ht₀, hl₁, hl₂, hl₂.trans_lt hb, ?_⟩
  have hprof := Dyadic.profile hg.1 hc hr ν.2 hv hl htiny m hx hy
  have hrel := (hh γ hg (hsmall.trans (min_le_left _ _)) P hP m ν).2.1
  have hν₀ := ν.2
  have hγ := hg.1
  rw [ha]
  exact ratio_bound hg (by positivity) (effectiveDiffusivity P hP m ν).2 hL hmom hprof hrel

/-- The extra three powers of the side, the velocity, and the moment
amplitude give the exponent in Lemma 9.8. -/
theorem final_scale (d : ℕ) {l C T K : ℝ} (hγ : 0 < γ)
    (hl : 0 < l) (hC : 0 < C) (hT : 0 ≤ T) (hK : 0 < K)
    (hb : l ≤ 81 * A * Real.sqrt (gaussianLogScale γ)) :
    C * (T * Real.sqrt (gaussianLogScale γ)) * (K * eta γ) * l^(d+3) ≤
      C * T * K * (81*A)^(d+3) * Real.sqrt γ * gaussianLogScale γ ^ (((d : ℝ)+11)/2) := by
  have hℓ := gaussianLogScale_pos γ
  have he : gaussianLogScale γ ^ (((d : ℝ)+11)/2) =
      (Real.sqrt (gaussianLogScale γ))^(d+3) * gaussianLogScale γ ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hℓ.le, ← Real.rpow_add hℓ]
    congr 1
    push_cast
    ring
  have hη := eta_pos hγ
  rw [he]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hb (d+3)) (by positivity)).trans_eq ?_
  have hprod : Real.sqrt (gaussianLogScale γ) * eta γ =
      Real.sqrt γ * gaussianLogScale γ ^ 4 := by
    unfold eta
    rw [← mul_assoc, mul_comm (Real.sqrt (gaussianLogScale γ)), mul_assoc,
      ← sq, Real.sq_sqrt hℓ.le]
    ring
  rw [mul_pow]
  calc
    _ = C * T * K * (81*A)^(d+3) * (Real.sqrt (gaussianLogScale γ) * eta γ) *
        (Real.sqrt (gaussianLogScale γ))^(d+3) := by ring
    _ = _ := by rw [hprod]; ring

end SpontaneousStochasticity.PathResults.GreenVariation
