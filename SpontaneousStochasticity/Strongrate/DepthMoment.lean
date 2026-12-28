module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Algsuperdiff.Section4.Provider.RegularityMoment.ScaleMoment

/-! # The depth moment at Hölder exponent one half -/

public section

namespace SpontaneousStochasticity.Strongrate

open MeasureTheory
open Algsuperdiff.Section4.Provider.Homogenization
open Algsuperdiff.Section4.Provider.RegularityMoment
open scoped ENNReal

/-- At the smallness threshold of §7, the tail of the half-Hölder depth gives
a uniform bound for the extended integral of `3^(2 d X)`. The tail and the
moment concern the same natural-valued depth. -/
theorem strongrate_depth_moment (d : ℕ) (hd : 2 ≤ d) (Creg : ℝ) (hC : 1 ≤ Creg) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℕ), Measurable X →
      ∀ gamma : ℝ, 0 < gamma → 32 * d * Creg * gamma * Real.log 3 ≤ 1 →
      (∀ N : ℕ, P {w | N ≤ X w} ≤ ENNReal.ofReal
        (Creg * Real.exp (-((1 - (1 : ℝ) / 2) ^ 2 * ((N : ℝ) - Creg)) /
          (Creg * gamma)))) →
      (∫⁻ w, ENNReal.ofReal ((3 : ℝ) ^ (2 * (d : ℝ) * (X w : ℝ))) ∂P) ≤
        ENNReal.ofReal B := by
  let c : ℝ := 2 * d
  let theta := 2 * c * Real.log 3
  let K := max 1 Creg * Real.exp (theta * (2 * Creg))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht : 0 ≤ theta := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hK : 1 ≤ K := by
    refine le_trans (le_max_left 1 Creg) ?_
    exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _))
      (Real.one_le_exp (mul_nonneg ht (by positivity)))
  have hratio : (3 : ℝ) ^ c * Real.exp (-theta) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
    have hlog : Real.log 2 ≤ Real.log 3 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hcc : 1 ≤ c := by dsimp [c]; linarith only [hd']
    have hprod := mul_le_mul_of_nonneg_right hcc hlog0
    calc
      _ ≤ Real.exp (-Real.log 2) := by
        apply Real.exp_le_exp.mpr
        dsimp only [theta]
        rw [mul_comm (Real.log 3) c]
        linarith only [hlog, hprod]
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  refine ⟨1 + 2 * K, by positivity, ?_⟩
  intro Ω _ P _ X hX gamma hg hsmall htail
  let Y : Ω → ℕ∞ := fun w => X w
  have hY : Measurable Y := Measurable.of_discrete.comp hX
  have hcg : 0 < Creg * gamma := mul_pos (zero_lt_one.trans_le hC) hg
  have htcg : theta * (8 * (Creg * gamma)) ≤ 1 := by
    convert hsmall using 1
    dsimp [theta, c]
    ring
  have htr : theta ≤ (8 * (Creg * gamma))⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos (by norm_num) hcg)]
    exact htcg
  have htail' (N : ℕ) : P {w | (N : ℕ∞) ≤ Y w} ≤
      ENNReal.ofReal (K * Real.exp (-(theta * (N : ℝ)))) := by
    simp only [Y, Nat.cast_le]
    by_cases hN : 2 * Creg ≤ (N : ℝ)
    · have hshift : (N : ℝ) / 2 ≤ (N : ℝ) - Creg := by linarith only [hN]
      have hthetaN : theta * (N : ℝ) ≤ ((N : ℝ) - Creg) / (4 * (Creg * gamma)) := by
        calc
          _ ≤ (8 * (Creg * gamma))⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg N)
          _ = ((N : ℝ) / 2) / (4 * (Creg * gamma)) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hshift (by positivity)
      have hCK : Creg ≤ K :=
        (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (mul_nonneg ht (by positivity))))
      refine (htail N).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul hCK _ (Real.exp_nonneg _) (zero_le_one.trans hK)
      apply Real.exp_le_exp.mpr
      rw [show -((1 - (1 : ℝ) / 2) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma) =
        -(((N : ℝ) - Creg) / (4 * (Creg * gamma))) by ring]
      exact neg_le_neg hthetaN
    · refine (prob_le_one : P _ ≤ 1).trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [K]
      rw [mul_assoc, ← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_exp (by
          rw [← sub_eq_add_neg, ← mul_sub]
          exact mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hN))))
  have hbound := lintegral_homMinimalScaleFactor_le_trunc hY 0 hc
    (zero_le_one.trans hK) htail' hratio
  simp only [homMinimalScaleFactor, Y, enatThreeRpow_coe, Nat.cast_zero, mul_zero,
    Real.rpow_zero, ENNReal.ofReal_one, zero_add, pow_one] at hbound
  refine hbound.trans ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity : 0 ≤ 2 * K), ENNReal.ofReal_one]
  apply add_le_add_right _ _
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (zero_le_one.trans hK) (hratio.trans (by norm_num))) (by norm_num))

end SpontaneousStochasticity.Strongrate
