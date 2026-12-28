module

public import SpontaneousStochasticity.PathResults.Interfaces.FixedTime
import SpontaneousStochasticity.Gauss.Asymptotics
import SpontaneousStochasticity.SpreadingTheorem.Threshold

/-! # The two choices of probability order for fixed-time spreading -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Filter Set Gauss PathResults SpreadingTheorem MeasureTheory Homogenization
open scoped Topology

noncomputable section

/-- The order used for the high-probability estimates. -/
@[expose] def sharpOrder (γ : ℝ) : ℝ :=
  Real.rpow γ (-(1 : ℝ) / 2) * Real.rpow (gaussianLogScale γ) (-8 : ℝ)

/-- The high-probability order eventually dominates the logarithmic order. -/
theorem order_threshold : ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g → gaussianLogScale γ ≤ sharpOrder γ := by
  have ht : Tendsto (fun x : ℝ => Real.sqrt x * gaussianLogScale x ^ (9 : ℕ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_natCast] using
      gaussian_rpow_logScale_tendsto_zero (a := 1 / 2) (b := ((9 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨g, hg, hcap, hsmall⟩ :=
    gaussian_exists_gamma_threshold (ht.eventually_lt_const zero_lt_one)
  refine ⟨g, hg, hcap, fun γ hγ hγg => ?_⟩
  have hl := gaussianLogScale_pos γ
  have horder : sharpOrder γ = 1 / (Real.sqrt γ * gaussianLogScale γ ^ 8) := by
    rw [sharpOrder, Real.rpow_eq_pow, Real.rpow_eq_pow, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hγ.le,
      Real.rpow_neg hl.le, Real.sqrt_eq_rpow, ← mul_inv, ← one_div,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [horder, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (hsmall γ hγ hγg).le

/-- The Gaussian error at the power order is at most twice the fourth root. -/
theorem error_sharp {γ : ℝ} (hγ : 0 < γ) (hp : gaussianLogScale γ ≤ sharpOrder γ) :
    gaussianError γ (sharpOrder γ) ≤ 2 * γ ^ (1 / 4 : ℝ) := by
  have hl := gaussianLogScale_pos γ
  have hs : Real.sqrt (sharpOrder γ) =
      γ ^ (-(1 : ℝ) / 4) * gaussianLogScale γ ^ (-(4 : ℝ)) := by
    rw [sharpOrder, Real.rpow_eq_pow, Real.rpow_eq_pow, Real.sqrt_mul (Real.rpow_nonneg hγ.le _), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le, ← Real.rpow_mul hl.le]
    norm_num
  have hscale : gaussianLogScale γ ^ 4 * (Real.sqrt γ * Real.sqrt (sharpOrder γ)) =
      γ ^ (1 / 4 : ℝ) := by
    rw [hs, Real.rpow_neg hl.le,
      show gaussianLogScale γ ^ (4 : ℝ) = gaussianLogScale γ ^ (4 : ℕ) by norm_cast]
    calc
      _ = Real.sqrt γ * γ ^ (-(1 : ℝ) / 4) := by field_simp
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ]; norm_num
  have hp0 : 0 ≤ sharpOrder γ := hl.le.trans hp
  have htwo : Real.sqrt 2 ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
  calc
    gaussianError γ (sharpOrder γ) ≤
        gaussianLogScale γ ^ 4 * Real.sqrt (γ * (2 * sharpOrder γ)) := by
      unfold gaussianError
      gcongr
      linarith
    _ = Real.sqrt 2 * (gaussianLogScale γ ^ 4 *
        (Real.sqrt γ * Real.sqrt (sharpOrder γ))) := by
      rw [Real.sqrt_mul hγ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ _ := by rw [hscale]; gcongr

/-- The failure probability at the logarithmic order is bounded by the exponent. -/
theorem log_failure {γ : ℝ} (hγ : 0 < γ) :
    Real.exp (-gaussianLogScale γ) ≤ γ := by
  calc
    _ ≤ Real.exp (Real.log γ) := by
      apply Real.exp_le_exp.mpr
      unfold gaussianLogScale
      linarith only [neg_le_abs (Real.log γ)]
    _ = γ := Real.exp_log hγ

/-- The logarithmic choice gives the mean rate after paying for the exceptional event. -/
theorem error_mean (C γ : ℝ) (hC : 0 < C) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    C * gaussianError γ (gaussianLogScale γ) + 2 * Real.exp (-gaussianLogScale γ) ≤
      (2 * C + 2) * Real.sqrt γ * gaussianLogScale γ ^ (9 / 2 : ℝ) := by
  have hl := gaussianLogScale_pos γ
  have hpow : gaussianLogScale γ ^ (9 / 2 : ℝ) =
      gaussianLogScale γ ^ 4 * Real.sqrt (gaussianLogScale γ) := by
    rw [show (9 / 2 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hl, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsmall : Real.exp (-gaussianLogScale γ) ≤
      Real.sqrt γ * gaussianLogScale γ ^ (9 / 2 : ℝ) := by
    calc
      _ ≤ γ := log_failure hγ
      _ ≤ Real.sqrt γ := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_one γ).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_ge hγ h1 (by norm_num))
      _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_rpow (gaussianLogScale_ge_one _) (by norm_num))
  have htwo : Real.sqrt 2 ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
  have he : gaussianError γ (gaussianLogScale γ) ≤
      2 * (Real.sqrt γ * gaussianLogScale γ ^ (9 / 2 : ℝ)) := by
    rw [gaussianError, ← two_mul, Real.sqrt_mul hγ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hpow]
    calc
      _ = Real.sqrt 2 * (Real.sqrt γ * (gaussianLogScale γ ^ 4 *
          Real.sqrt (gaussianLogScale γ))) := by ring
      _ ≤ _ := by gcongr
  linarith only [mul_le_mul_of_nonneg_left he hC.le, hsmall]

/-- At the power order both Gaussian estimates have the rates in Theorem 1.2. -/
theorem sharp_bounds {d : ℕ} {γ Cd C : ℝ} (hγ : 0 < γ)
    (hC : 0 < C) (hp : gaussianLogScale γ ≤ sharpOrder γ)
    {μ : ProbabilityMeasure (Vec d)}
    (h : gaussianBounds Cd C (gaussianError γ (sharpOrder γ)) μ) :
    gaussianBounds Cd (2 * C + 2) (γ ^ (1 / 4 : ℝ)) μ := by
  have he := error_sharp hγ hp
  have hnon : 0 ≤ gaussianError γ (sharpOrder γ) := by
    unfold gaussianError
    positivity
  have ha : 0 ≤ (d : ℝ) / (d + 1) := by positivity
  have ha1 : (d : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpow : gaussianError γ (sharpOrder γ) ^ ((d : ℝ) / (d + 1)) ≤
      2 * (γ ^ (1 / 4 : ℝ)) ^ ((d : ℝ) / (d + 1)) := by
    refine (Real.rpow_le_rpow hnon he ha).trans ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hγ.le _)]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1).trans_eq
      (Real.rpow_one 2)
  constructor
  · exact h.1.trans ((mul_le_mul_of_nonneg_left he hC.le).trans (by
      nlinarith [Real.rpow_nonneg hγ.le (1 / 4 : ℝ)]))
  · intro r hr y
    refine (h.2 r hr y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hpow hC.le
    have hz := Real.rpow_nonneg (Real.rpow_nonneg hγ.le (1 / 4 : ℝ)) ((d : ℝ) / (d + 1))
    nlinarith

end

end SpontaneousStochasticity.Deductions.Spreading
