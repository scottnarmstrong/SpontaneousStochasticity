module

public import SpontaneousStochasticity.PathResults.FreeResponse.Integrals
import SpontaneousStochasticity.Gauss.Parameters
import SpontaneousStochasticity.Gauss.Asymptotics

/-! # The scale bracket and the logarithmic error rate -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

variable {A C t R l : ℝ} {M : ℤ}

@[expose] def rate (d : ℕ) (γ : ℝ) :=
  γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2)

@[expose] def spatialConst (d : ℕ) (A C : ℝ) :=
  factor d C * C * (81*A)^d * 9

theorem spatialConst_pos (d : ℕ) (hA : 1 ≤ A) (hC : 0 < C) : 0 < spatialConst d A C := by
  have := factor_pos d hC
  unfold spatialConst
  positivity

theorem gamma_rate (d : ℕ) (hg : 0 < γ) : γ ≤ rate d γ :=
  le_mul_of_one_le_right hg.le (Real.one_le_rpow (gaussianLogScale_ge_one _) (by positivity))

theorem time_bound {c : ℝ} (hc : 0 < c) (hg : 0 < γ ∧ γ ≤ 1/32) (hgc : γ ≤ c)
    (t : ℝ≥0) (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) 0) :
    (t : ℝ) ≤ 9 := by
  have h := (gaussian_spreading_time_bounds hg hc t 0 hm).1
  change Real.sqrt (c / γ) * (t : ℝ) / 9 < (3:ℝ) ^ ((2 - γ) * ((0:ℤ):ℝ)) at h
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero] at h
  have hd : 1 ≤ Real.sqrt (c/γ) := Real.one_le_sqrt.mpr ((one_le_div hg.1).mpr hgc)
  linarith [le_mul_of_one_le_left t.coe_nonneg hd]

theorem side_bounds (hA : 1 ≤ A) (hR : R ∈ Icc (1 : ℝ) 3) (ht : 0 < t)
    (hM : diffusiveSide γ A (R^2/t) t M) :
    1 ≤ (3:ℝ)^M ∧ (3:ℝ)^M ≤ 81*A * Real.sqrt (gaussianLogScale γ) := by
  unfold diffusiveSide at hM
  have hr := hR.1
  dsimp only at hM
  rw [div_mul_cancel₀ _ ht.ne', Real.sqrt_sq (by linarith : 0 ≤ R),
    zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0)] at hM
  norm_num only [zpow_ofNat] at hM
  have hs := Real.one_le_sqrt.mpr (gaussianLogScale_ge_one γ)
  have he := one_le_mul_of_one_le_of_one_le hA hs
  have hi := one_le_mul_of_one_le_of_one_le he hr
  constructor
  · linarith [hM.1]
  · linarith [hM.2, mul_le_mul_of_nonneg_left hR.2 (zero_le_one.trans he)]

private theorem log_bound (d : ℕ) (γ : ℝ) :
    Real.sqrt (gaussianLogScale γ) * Real.sqrt (gaussianLogScale γ)^d ≤
      gaussianLogScale γ ^ (9 + (d:ℝ)/2) := by
  have hp := gaussianLogScale_pos γ
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (gaussianLogScale_ge_one _) (by linarith)

/-- The volume and gradient losses fit in the stated logarithmic power. -/
theorem local_rate (d : ℕ) (hA : 1 ≤ A) (hC : 0 < C) (hg : γ ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 9) (hl : 1 ≤ l)
    (hl' : l ≤ 81*A * Real.sqrt (gaussianLogScale γ)) :
    localError d l C γ t ≤ spatialConst d A C * rate d γ := by
  have hf := factor_pos d hC
  have hg0 := hg.1
  have ht0 := ht.1
  have hs := gaussianLogScale_pos γ
  have h4 : γ^4 ≤ γ := pow_le_of_le_one hg0.le hg.2 (by norm_num)
  let L := Real.sqrt (gaussianLogScale γ)
  calc
    _ ≤ factor d C * γ * (C * L) * (81*A*L)^d * 9 := by
      unfold localError
      dsimp [L]
      gcongr
      exact ht.2
    _ = spatialConst d A C * γ * (L * L^d) := by rw [mul_pow]; unfold spatialConst; ring
    _ ≤ _ := by
      unfold rate
      rw [← mul_assoc (spatialConst d A C) γ]
      exact mul_le_mul_of_nonneg_left (log_bound d γ)
        (mul_nonneg (spatialConst_pos d hA hC).le hg0.le)

theorem tail_rate (d : ℕ) (hg : γ ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 9) :
    4 * (γ⁻¹ * (2*γ^4*t)) ≤ 72 * rate d γ := by
  have hp := hg.1
  have h3 : γ^3 ≤ γ := pow_le_of_le_one hp.le hg.2 (by norm_num)
  calc
    _ = 8*γ^3*t := by field_simp; ring
    _ ≤ 8*γ*9 := by have := ht.1; gcongr; exact ht.2
    _ ≤ _ := by linarith [gamma_rate d hp]

theorem exceptional_rate (d : ℕ) (hC : 0 < C) (hg : γ ∈ Ioc (0:ℝ) 1) :
    C * γ^4 * (2 + 4*(γ⁻¹*9)) ≤ (38*C) * rate d γ := by
  have hp := hg.1
  have h3 : γ^3 ≤ γ := pow_le_of_le_one hp.le hg.2 (by norm_num)
  have h4 : γ^4 ≤ γ := pow_le_of_le_one hp.le hg.2 (by norm_num)
  calc
    _ = C * (2*γ^4 + 36*γ^3) := by field_simp; ring
    _ ≤ C * (2*γ + 36*γ) := by gcongr
    _ = 38*C*γ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gamma_rate d hp) (by positivity)

end

end SpontaneousStochasticity.PathResults.FreeResponse
