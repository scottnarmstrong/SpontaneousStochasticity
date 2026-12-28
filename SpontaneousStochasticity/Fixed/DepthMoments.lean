module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Moments of the fixed-cutoff depth -/

public section

namespace SpontaneousStochasticity.Fixed

open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem fixed_summable_stretched_exp {c : ℝ} (hc : 0 < c) (D : ℝ) :
    Summable (fun n : ℕ => Real.exp (D * ((n : ℝ) + 1) - c * (3 : ℝ) ^ (c * (n : ℝ)))) := by
  let a := c * Real.log 3
  have ha : 0 < a := mul_pos hc (Real.log_pos (by norm_num))
  have he (n : ℕ) : (3 : ℝ) ^ (c * (n : ℝ)) = Real.exp (a * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp only [a]
    ring
  have hlim : Tendsto (fun n : ℕ => c * Real.exp (a * (n : ℝ)) / (a * (n : ℝ))) atTop atTop := by
    have := (Real.tendsto_mul_exp_add_div_pow_atTop c 0 1 hc).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    simpa only [add_zero, pow_one, Function.comp_def] using this
  have hbound : ∀ᶠ n : ℕ in atTop, D * ((n : ℝ) + 1) - c * (3 : ℝ) ^ (c * (n : ℝ)) ≤ -(n : ℝ) := by
    filter_upwards [hlim.eventually_ge_atTop ((2 * |D| + 1) / a),
      eventually_ge_atTop 1] with n hn hn₁
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
    have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
    have h := (le_div_iff₀ (mul_pos ha hn₀)).mp hn
    rw [div_mul_eq_mul_div, mul_left_comm (2 * |D| + 1), mul_div_cancel_left₀ _ ha.ne'] at h
    have hh := mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith only [hn'] : 0 ≤ (n : ℝ) + 1)
    have hD := mul_le_mul_of_nonneg_left hn' (abs_nonneg D)
    rw [he]
    linarith only [h, hh, hD]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  apply (summable_nat_add_iff N).mp
  exact ((summable_nat_add_iff N).mpr Real.summable_exp_neg_nat).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) (fun n => Real.exp_le_exp.mpr (hN (n + N) (Nat.le_add_left _ _)))

/-- A stretched-exponential depth tail gives uniform moments of every
exponential in the depth. The bound is uniform over the underlying law. -/
theorem fixed_depth_exponential_moment {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → ℕ∞), Measurable X →
      (∀ k : ℕ, μ {ω | (k : ℕ∞) < X ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (D * ((X ω).toNat : ℝ))) ∂μ) ≤ ENNReal.ofReal B := by
  let a (n : ℕ) := Real.exp (D * ((n : ℝ) + 1) - c * (3 : ℝ) ^ (c * (n : ℝ)))
  have ha : Summable a := fixed_summable_stretched_exp hc D
  have han (n : ℕ) : 0 ≤ a n := Real.exp_nonneg _
  let B := 1 + ∑' n : ℕ, C * a n
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun n => mul_nonneg hC (han n))
  refine ⟨B, hB, ?_⟩
  intro Ω _ μ _ X hX htail
  let A (n : ℕ) := {ω | (n : ℕ∞) < X ω}
  let f (n : ℕ) : Ω → ℝ≥0∞ :=
    (A n).indicator (fun _ => ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))))
  have hA (n : ℕ) : MeasurableSet (A n) := hX (Set.to_countable (Ioi (n : ℕ∞))).measurableSet
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hA n)
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (D * ((X ω).toNat : ℝ))) ≤ 1 + ∑' n : ℕ, f n ω := by
    cases h : (X ω).toNat with
    | zero =>
      rw [Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_add_of_nonneg_right zero_le
    | succ n =>
      have hn : (n : ℕ∞) < X ω :=
        (Nat.cast_lt.mpr (show n < (X ω).toNat by omega)).trans_le (ENat.natCast_toNat_le_self _)
      calc
        _ = f n ω := by
          rw [Nat.cast_succ]
          unfold f
          rw [indicator_of_mem (show ω ∈ A n from hn)]
        _ ≤ ∑' k : ℕ, f k ω := ENNReal.le_tsum (f := fun k => f k ω) n
        _ ≤ _ := le_add_of_nonneg_left zero_le
  calc
    _ ≤ ∫⁻ ω, (1 + ∑' n : ℕ, f n ω) ∂μ := lintegral_mono he
    _ = 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))) * μ (A n) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => (hf n).aemeasurable)]
      congr 1
      apply tsum_congr
      intro n
      simp only [f, lintegral_indicator (hA n), lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal B := by
      dsimp only [B]
      rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg (fun n => mul_nonneg hC (han n))),
        ENNReal.ofReal_one,
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (han n)) (ha.mul_left C)]
      apply add_le_add_right
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ ≤ ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))) *
            ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))) :=
          mul_le_mul_right (htail n) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          dsimp only [a]
          rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
          congr 1
          ring

/-- The factor (3^{{D X}}) belongs to every finite positive
moment with constants depending on the depth-tail constants and the order. -/
theorem fixed_depth_rpow_moment {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (D : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → ℕ∞), Measurable X →
      (∀ k : ℕ, μ {ω | (k : ℕ∞) < X ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
      eLpNorm (fun ω => (3 : ℝ) ^ (D * ((X ω).toNat : ℝ))) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal B := by
  obtain ⟨B, hB, hmoment⟩ := fixed_depth_exponential_moment hc hC (Real.log 3 * D * p)
  refine ⟨B ^ p⁻¹, Real.rpow_pos_of_pos hB _, ?_⟩
  intro Ω _ μ _ X hX htail
  let f (ω : Ω) := (3 : ℝ) ^ (D * ((X ω).toNat : ℝ))
  have hnat : Measurable (fun ω => ((X ω).toNat : ℝ)) :=
    (measurable_of_countable (fun x : ℕ∞ => (x.toNat : ℝ))).comp hX
  have hf : Measurable f := measurable_const.pow (hnat.const_mul D)
  have he (ω : Ω) : ‖f ω‖ₑ ^ p =
      ENNReal.ofReal (Real.exp ((Real.log 3 * D * p) * ((X ω).toNat : ℝ))) := by
    have hbase : 0 ≤ f ω := Real.rpow_nonneg (by norm_num) _
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hbase, ENNReal.ofReal_rpow_of_nonneg hbase hp.le]
    congr 1
    dsimp only [f]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  change eLpNorm f (ENNReal.ofReal p) μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
    ← ENNReal.ofReal_rpow_of_nonneg hB.le (inv_nonneg.mpr hp.le)]
  simp_rw [he]
  exact ENNReal.rpow_le_rpow (hmoment μ X hX htail) (inv_nonneg.mpr hp.le)

end SpontaneousStochasticity.Fixed
