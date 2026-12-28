module

public import SpontaneousStochasticity.Deductions.Tightness.GridDecay

/-! # Choosing containment and mesh scales on a prescribed exit event -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter MeasureTheory PathResults Set
open Interfaces.Tight
open scoped ENNReal NNReal Topology

/-- At fixed small spatial scale, the probability of one of the rapid exits
over the time mesh vanishes as the scale gap grows. -/
theorem local_error_tendsto_zero {γ c : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < c)
    (N : ℕ) (T : ℝ≥0) :
    Tendsto (fun q : ℕ =>
      ENNReal.ofReal ((T : ℝ) / gridTime γ c N q + 1) *
        ENNReal.ofReal (Real.exp (-(c * (3 : ℝ) ^ q / 2)))) atTop (𝓝 0) := by
  let D := (4 / c) * (3 : ℝ) ^ ((2 - γ) * ((N : ℝ) + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  have hb (q : ℕ) : (gridTime γ c N q)⁻¹ ≤ D * (3 : ℝ) ^ q := by
    rw [mesh_inv γ hc]
    apply mul_le_mul_of_nonneg_left _ hD.le
    calc
      _ ≤ ((3 : ℝ) ^ q) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith [hg.1])
      _ = _ := Real.rpow_one _
  let a (q : ℕ) := (c / 2) * (3 : ℝ) ^ q
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop (half_pos hc)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ha
  have hl : Tendsto (fun q => (T : ℝ) * D * (2 / c) * (a q * Real.exp (-a q)) +
      Real.exp (-a q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, mul_zero, zero_add] using
      (hp.const_mul ((T : ℝ) * D * (2 / c))).add he
  have hlim : Tendsto (fun q : ℕ => ((T : ℝ) / gridTime γ c N q + 1) *
      Real.exp (-(c * (3 : ℝ) ^ q / 2))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hl
    · exact Eventually.of_forall fun q => by unfold gridTime tightnessDiscount; positivity
    · exact Eventually.of_forall fun q => by
        rw [div_eq_mul_inv]
        calc
          _ ≤ ((T : ℝ) * (D * (3 : ℝ) ^ q) + 1) *
              Real.exp (-(c * (3 : ℝ) ^ q / 2)) := by gcongr; exact hb q
          _ = _ := by
            have heq : c * (3 : ℝ) ^ q / 2 = a q := by dsimp [a]; ring
            rw [heq]
            dsimp [a]
            field_simp
  have h := ENNReal.tendsto_ofReal hlim
  have hnonneg (q : ℕ) : 0 ≤ (T : ℝ) / gridTime γ c N q + 1 := by
    unfold gridTime tightnessDiscount
    positivity
  simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_mul (hnonneg _)] using h

/-- The probability of leaving a growing cube before the fixed time horizon
vanishes on the large-scale exit event. -/
theorem containment_error_tendsto_zero {γ c : ℝ} (hc : 0 < c) (T : ℝ≥0) :
    Tendsto (fun R : ℕ => ENNReal.ofReal
      (Real.exp (tightnessDiscount γ 0 * (T : ℝ) - c * (3 : ℝ) ^ R))) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop hc
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have hl := he.const_mul (Real.exp (tightnessDiscount γ 0 * (T : ℝ)))
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  simpa only [Function.comp_def, ← Real.exp_add, mul_zero, sub_eq_add_neg] using hl

/-- The choice of time mesh makes the discounted two-step horizon exactly
half the exit-gap exponent. -/
theorem mesh_exponent (γ : ℝ) {c : ℝ} (hc : 0 < c) (N q : ℕ) :
    tightnessDiscount γ (-(N : ℤ) - q) *
        ((2 * (gridTime γ c N q).toNNReal : ℝ≥0) : ℝ) -
        c * (3 : ℝ) ^ ((q : ℤ)) = -(c * (3 : ℝ) ^ q / 2) := by
  rw [NNReal.coe_mul, NNReal.coe_two, Real.coe_toNNReal _ (mesh_pos γ hc N q).le,
    zpow_natCast]
  unfold gridTime
  have h : tightnessDiscount γ (-(N : ℤ) - q) ≠ 0 := by unfold tightnessDiscount; positivity
  field_simp
  ring

end SpontaneousStochasticity.Deductions.Tightness
