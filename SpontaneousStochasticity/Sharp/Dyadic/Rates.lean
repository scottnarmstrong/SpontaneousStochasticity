module

public import SpontaneousStochasticity.Gauss.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Moment order, common elliptic error and localization radius. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Gauss Set

noncomputable section

variable {γ A C K c : ℝ}

/-- The factor in the moment order pays for all centers and both cube sizes. -/
@[expose] def factor (d : ℕ) : ℝ := 10 + 50 * d

theorem factor_one (d : ℕ) : 1 ≤ factor d := by
  unfold factor
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- The error common to all the elliptic comparisons. -/
@[expose] def budget (d : ℕ) (C : ℝ) : ℝ := 1 + C * (10 + Real.sqrt (factor d + 1))

/-- Size of the elliptic error before multiplication by the dimension-dependent constant. -/
@[expose] def weight (γ A : ℝ) : ℝ := Real.sqrt γ * gaussianLogScale γ ^ 3 * Real.sqrt A

theorem budget_one (d : ℕ) (hc : 0 < C) : 1 ≤ budget d C :=
  le_add_of_nonneg_right (by positivity)

theorem weight_lower (hg : 0 < γ) (ha : gaussianLogScale γ ≤ A) :
    Real.sqrt γ ≤ weight γ A := by
  have hl := gaussianLogScale_ge_one γ
  have h := Real.one_le_sqrt.mpr (hl.trans ha)
  exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hl)).trans
    (le_mul_of_one_le_right (by positivity) h)

/-- Both the profile mismatch and the moment term fit in the common error. -/
theorem error_rate (d : ℕ) (hc : 0 < C) (hg : 0 < γ) (hg' : γ ≤ 1)
    (ha : gaussianLogScale γ ≤ A) {e : ℝ} (he : e ≤ 10 * (γ * gaussianLogScale γ)) :
    C * (e + gaussianLogScale γ ^ 3 * Real.sqrt (γ * (factor d * A + gaussianLogScale γ))) ≤
      budget d C * weight γ A := by
  have hl := gaussianLogScale_ge_one γ
  have hA := hl.trans ha
  have he' : e ≤ 10 * weight γ A := by
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hA))
    exact mul_le_mul (Real.le_sqrt_of_sq_le (by nlinarith))
      (by simpa using pow_le_pow_right₀ hl (show 1 ≤ 3 by decide)) (by linarith) (by positivity)
  have hf := factor_one d
  have hq : Real.sqrt (γ * (factor d * A + gaussianLogScale γ)) ≤
      Real.sqrt γ * (Real.sqrt (factor d + 1) * Real.sqrt A) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ factor d + 1), ← Real.sqrt_mul hg.le]
    gcongr
    linarith
  calc
    _ ≤ C * (10 * weight γ A + gaussianLogScale γ ^ 3 *
        (Real.sqrt γ * (Real.sqrt (factor d + 1) * Real.sqrt A))) := by gcongr
    _ = (budget d C - 1) * weight γ A := by unfold budget weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      ((Real.sqrt_nonneg γ).trans (weight_lower hg ha))

/-- If the moment is too large, the final rate already controls the diameter. -/
theorem high_order (d : ℕ) (hc : 0 < C) (hg : 0 < γ) (ha : gaussianLogScale γ ≤ A)
    (hq : C⁻¹ * γ⁻¹ * (gaussianLogScale γ)⁻¹ < factor d * A) :
    1 ≤ Real.sqrt (C * factor d) * (gaussianLogScale γ * weight γ A) := by
  have hl := gaussianLogScale_ge_one γ
  have hp := gaussianLogScale_pos γ
  have hA := hp.trans_le ha
  have hf := zero_lt_one.trans_le (factor_one d)
  have h : 1 ≤ C * factor d * (γ * (gaussianLogScale γ * A)) := by
    field_simp at hq
    linarith
  refine (Real.one_le_sqrt.mpr h).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hg.le, Real.sqrt_mul hp.le]
  unfold weight
  have hs : Real.sqrt (gaussianLogScale γ) ≤ gaussianLogScale γ * gaussianLogScale γ ^ 3 :=
    (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩).trans
      (le_mul_of_one_le_right hp.le (one_le_pow₀ hl))
  rw [show gaussianLogScale γ * (Real.sqrt γ * gaussianLogScale γ ^ 3 * Real.sqrt A) =
      Real.sqrt γ * (gaussianLogScale γ * gaussianLogScale γ ^ 3 * Real.sqrt A) by ring]
  gcongr

/-- Union bound in real arithmetic for two sizes at each time and grid point. -/
theorem count_tail (d : ℕ) (hg : 0 < γ) (ha : gaussianLogScale γ ≤ A) {p : ℝ}
    (hp : p ≤ A) {j z : ℝ} (hj : j ≤ 2 * gaussianLogScale γ)
    (hz : z ≤ (50 * γ⁻¹) ^ d) (hz' : 0 ≤ z) :
    (j + 1) * (2 * z) * Real.exp (-(factor d * A)) ≤ Real.exp (-p) := by
  have hl := gaussianLogScale_ge_one γ
  have hA := hl.trans ha
  have hz1 : 50 * γ⁻¹ ≤ Real.exp (50 * A) := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50)
    rw [← Real.log_le_iff_le_exp (by positivity : 0 < 50 * γ⁻¹),
      Real.log_mul (by norm_num) (by positivity), Real.log_inv]
    unfold gaussianLogScale at ha
    linarith [neg_le_abs (Real.log γ)]
  have hj1 : (j + 1) * 2 ≤ Real.exp (6 * A) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [← mul_assoc]
  calc
    _ ≤ Real.exp (6 * A) * Real.exp (50 * A) ^ d * Real.exp (-(factor d * A)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hj1
        (hz.trans (pow_le_pow_left₀ (by positivity) hz1 _)) hz' (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      unfold factor
      linarith

/-- A logarithmic enlargement makes the heat error smaller than γ. -/
theorem radius (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ 1 ≤ c * K ^ 2 := by
  let K := max 1 (Real.sqrt c⁻¹)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K, hk, ?_⟩
  have h : c⁻¹ ≤ K ^ 2 := (Real.sqrt_le_iff.mp (le_max_right 1 (Real.sqrt c⁻¹))).2
  exact (mul_inv_cancel₀ hc.ne').symm.le.trans (mul_le_mul_of_nonneg_left h hc.le)

theorem exp_loss (hc : 0 < c) (hk : 1 ≤ K) (hr : 1 ≤ c * K ^ 2) (hg : 0 < γ)
    {u : ℝ} (hu : K * Real.sqrt (gaussianLogScale γ) ≤ u) :
    Real.exp (-c * u ^ 2) ≤ γ := by
  have hl := gaussianLogScale_pos γ
  rw [← Real.le_log_iff_exp_le hg]
  have h : gaussianLogScale γ ≤ c * u ^ 2 := by
    calc
      _ ≤ c * K ^ 2 * gaussianLogScale γ := le_mul_of_one_le_left hl.le hr
      _ = c * (K * Real.sqrt (gaussianLogScale γ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hl.le, mul_assoc]
      _ ≤ _ := by gcongr
  unfold gaussianLogScale at h
  linarith [neg_le_abs (Real.log γ)]

open Filter
open scoped Topology

/-- All smallness requirements are independent of time, viscosity and moment. -/
theorem threshold (c : ℝ) (hk : 1 ≤ K) {g : ℝ} (h : 0 < g) :
    ∃ δ : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ δ.val →
      γ ≤ g ∧ c⁻¹ ≤ gaussianLogScale γ ∧ γ * gaussianLogScale γ ≤ 1/20 ∧
        9 * (K * Real.sqrt (gaussianLogScale γ)) ≤ γ⁻¹ := by
  have ht : Tendsto (fun u : ℝ => u * gaussianLogScale u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using
      gaussian_rpow_logScale_tendsto_zero (a := 1) (b := 1) one_pos zero_le_one
  suffices hh : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ g ∧ c⁻¹ ≤ gaussianLogScale u ∧
      u * gaussianLogScale u ≤ 1/20 ∧ 9 * (K * Real.sqrt (gaussianLogScale u)) ≤ u⁻¹ by
    obtain ⟨δ, hp, hu, he⟩ := gaussian_exists_gamma_threshold hh
    exact ⟨⟨δ, hp, hu⟩, he⟩
  have hk' := zero_lt_one.trans_le hk
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds,
    gaussian_logScale_tendsto_atTop.eventually_ge_atTop c⁻¹,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 20)),
    ht.eventually (ge_mem_nhds (by positivity : 0 < 1 / (9 * K)))] with u hu ug hl hs hs'
  change 0 < u at hu
  refine ⟨ug, hl, hs, ?_⟩
  rw [← one_div, le_div_iff₀ hu]
  have hL := gaussianLogScale_ge_one u
  have hh : Real.sqrt (gaussianLogScale u) ≤ gaussianLogScale u :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact le_trans (by gcongr) (show 9 * (K * gaussianLogScale u) * u ≤ 1 by
    linarith only [(le_div_iff₀ (by positivity : 0 < 9 * K)).mp hs'])

end

end SpontaneousStochasticity.Sharp.Dyadic
