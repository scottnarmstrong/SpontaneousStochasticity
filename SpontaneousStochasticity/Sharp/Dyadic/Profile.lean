module

public import SpontaneousStochasticity.Gauss.Asymptotics
public import SpontaneousStochasticity.Interfaces.Gauss
import SpontaneousStochasticity.Gauss.Variance

/-! Comparison of the spreading diffusivity with the local elliptic profile. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Gauss
open scoped NNReal

noncomputable section

variable {γ c R ν : ℝ}

/-- The inviscid length fixes the comparison diffusivity for every allowed viscosity. -/
theorem spreading (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < c)
    {t : ℝ≥0} (ht : 0 < t) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) m)
    (hv : ν ≤ (3 : ℝ) ^ (γ * m)) :
    let r := inviscidSpreadingLength hg hc t
    0 < r ∧ Real.sqrt (c / γ) * r ^ γ * t = r ^ 2 ∧ ν ≤ r ^ γ := by
  intro r
  have hr : 0 < r := gaussian_spreadingLength_pos hg hc ht
  refine ⟨hr, ?_, hv.trans ?_⟩
  · have he : r ^ (2 - γ) = Real.sqrt (c / γ) * t := by
      have hp : 0 < 2 - γ := by linarith only [hg.2]
      change ((Real.sqrt (c / γ) * (t : ℝ)) ^ (1 / (2 - γ))) ^ (2 - γ) = _
      rw [← Real.rpow_mul (by positivity : 0 ≤ Real.sqrt (c / γ) * (t : ℝ)),
        div_mul_cancel₀ _ hp.ne', Real.rpow_one]
    rw [mul_right_comm, ← he, ← Real.rpow_add hr, sub_add_cancel, Real.rpow_two]
  · rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast]
    exact Real.rpow_le_rpow (by positivity) hm.1 hg.1.le

private theorem reciprocal_error {x a : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ 1 / 4) (he : |x ^ 2 - 1| ≤ a) : |x⁻¹ - 1| ≤ 2 * a := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  have hx' : 1 / 2 ≤ x := by nlinarith
  have h : |1 - x| ≤ a := by
    have hh : |1 - x| * (1 + x) = |x ^ 2 - 1| := by
      rw [← abs_of_nonneg (show 0 ≤ 1 + x by linarith), ← abs_mul, abs_sub_comm (x ^ 2)]
      ring_nf
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ 1 + x)).trans (hh.le.trans he)
  rw [← one_div, div_sub_one (by linarith : x ≠ 0), abs_div, abs_of_nonneg hx]
  exact (div_le_iff₀ (by linarith : 0 < x)).mpr (by nlinarith [abs_nonneg (1-x)])

private theorem profile_sq (hg : 0 < γ) (hc : 0 < c) (hr : 0 < R)
    (n : ℤ) (ν : ℝ) :
    let a := Real.sqrt (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * n))
    let b := Real.sqrt (c / γ) * R ^ γ
    (a / b) ^ 2 = (ν / b) ^ 2 + ((3 : ℝ) ^ n / R) ^ (2 * γ) := by
  intro a b
  have hz : (3 : ℝ) ^ (2 * γ * n) = ((3 : ℝ) ^ n) ^ (2 * γ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast]
  have hR : R ^ (2 * γ) = (R ^ γ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hr.le, Real.rpow_two]
  unfold a b
  rw [div_pow, Real.sq_sqrt (by positivity), add_div, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    hz, Real.div_rpow (by positivity) hr.le, hR]
  congr 1
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ (by positivity : c / γ ≠ 0)]

/-- On the full range of cube sides the relative error is at most ten times
the disorder times its logarithmic factor. -/
theorem profile (hg : 0 < γ) (hc : 0 < c) (hr : 0 < R)
    (hv : 0 < ν) (hv' : ν ≤ R ^ γ) (hlarge : c⁻¹ ≤ gaussianLogScale γ)
    (hsmall : γ * gaussianLogScale γ ≤ 1 / 20) (n : ℤ)
    (hl : γ ≤ (3 : ℝ) ^ n / R) (hu : (3 : ℝ) ^ n / R ≤ γ⁻¹) :
    let a := Real.sqrt (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * n))
    let b := Real.sqrt (c / γ) * R ^ γ
    |b / a - 1| ≤ 10 * (γ * gaussianLogScale γ) := by
  intro a b
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hvb : (ν / b) ^ 2 ≤ γ * gaussianLogScale γ := by
    calc
      _ ≤ (R ^ γ / b) ^ 2 := by gcongr
      _ = γ * c⁻¹ := by
        unfold b
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hp := Real.rpow_pos_of_pos hr γ
        field_simp
      _ ≤ _ := by gcongr
  let u := (3 : ℝ) ^ n / R
  have hp := hg.trans_le hl
  have hlog : |Real.log u| ≤ gaussianLogScale γ := by
    have h₁ := Real.log_le_log hg hl
    have h₂ := Real.log_le_log hp hu
    rw [Real.log_inv] at h₂
    unfold u gaussianLogScale
    exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log γ)],
      by linarith [neg_le_abs (Real.log γ)]⟩
  have ht : |Real.log u * (2 * γ)| ≤ 2 * (γ * gaussianLogScale γ) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
    nlinarith only [hlog, hg]
  have he : |u ^ (2 * γ) - 1| ≤ 4 * (γ * gaussianLogScale γ) := by
    rw [Real.rpow_def_of_pos hp]
    exact (Real.abs_exp_sub_one_le (by linarith only [ht, hsmall])).trans (by linarith only [ht])
  rw [show b / a = (a / b)⁻¹ by rw [inv_div], show (10:ℝ) = 2 * 5 by norm_num, mul_assoc]
  apply reciprocal_error (div_nonneg ha hb.le) (by linarith only [hsmall])
  rw [profile_sq hg hc hr, add_sub_assoc]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]
                                   linarith only [hvb, he])

end

end SpontaneousStochasticity.Sharp.Dyadic
