module

public import SpontaneousStochasticity.Fixed.Depth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summing the defect tails over all later scales -/

public section

namespace SpontaneousStochasticity.Fixed

open MeasureTheory Set
open scoped ENNReal

private theorem fixed_geometric_growth {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ q ^ n := one_le_pow₀ hq
    have hm := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hq)
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, hm, show q ^ n * q = q ^ n + q ^ n * (q - 1) by ring]

private theorem fixed_depth_tail_summand {c : ℝ} (hc : 0 < c) (k n : ℕ) :
    Real.exp (-c * (3 : ℝ) ^ (c * ((k + n : ℕ) : ℝ))) ≤
      Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))) *
        Real.exp (-(c * ((3 : ℝ) ^ c - 1)) * (n : ℝ)) := by
  let q := (3 : ℝ) ^ c
  have hq : 1 ≤ q := Real.one_le_rpow (by norm_num) hc.le
  have hcast (m : ℕ) : (3 : ℝ) ^ (c * (m : ℝ)) = q ^ m :=
    (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) c (m : ℝ)).trans (Real.rpow_natCast q m)
  rw [hcast, hcast, ← Real.exp_add, pow_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (fixed_geometric_growth hq n)
    (pow_nonneg (zero_le_one.trans hq) k)
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hq (n := k))
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hq))
  have hgrowth : q ^ k + (n : ℝ) * (q - 1) ≤ q ^ k * q ^ n := by
    linarith only [h₁, h₂, show q ^ k * (1 + (n : ℝ) * (q - 1)) =
      q ^ k + q ^ k * ((n : ℝ) * (q - 1)) by ring]
  change -c * (q ^ k * q ^ n) ≤ -c * q ^ k + -(c * (q - 1)) * (n : ℝ)
  calc
    _ ≤ -c * (q ^ k + (n : ℝ) * (q - 1)) := mul_le_mul_of_nonpos_left hgrowth (neg_nonpos.mpr hc.le)
    _ = _ := by ring

/-- The depth tail has a prefactor uniform over the law, cutoff scale and
test family. The only inputs to the prefactor are the scale-tail constants
and the threshold beyond which those tails apply. -/
theorem exists_fixedCutoffDepth_uniform_tail {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (k₀ : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (r : ℤ) (α δ : ℝ) (η : Ω → ℤ → ℝ),
      (∀ k : ℕ, k₀ ≤ k →
        μ {ω | δ * (3 : ℝ) ^ (-α * (k : ℝ)) < η ω (r + (k : ℤ))} ≤
          ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
      ∀ k : ℕ, μ {ω | (k : ℕ∞) < fixedCutoffDepth r α δ (η ω)} ≤
        ENNReal.ofReal (C' * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) := by
  let q := (3 : ℝ) ^ c
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hc
  let t := c * (q - 1)
  have ht : 0 < t := mul_pos hc (sub_pos.mpr hq)
  let S := ∑' n : ℕ, Real.exp (-t * (n : ℝ))
  have hs : Summable (fun n : ℕ => Real.exp (-t * (n : ℝ))) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht)
  have hS : 0 ≤ S := tsum_nonneg fun _ => Real.exp_nonneg _
  let M := Real.exp (c * (3 : ℝ) ^ (c * (k₀ : ℝ)))
  refine ⟨C * S + M, add_pos_of_nonneg_of_pos (mul_nonneg hC hS) (Real.exp_pos _), ?_⟩
  intro Ω _ μ _ r α δ η hη k
  by_cases hk : k₀ ≤ k
  · rw [fixedCutoffDepth_tail_set]
    let B := C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))
    have hB : 0 ≤ B := mul_nonneg hC (Real.exp_nonneg _)
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (B * Real.exp (-t * (n : ℝ))) := by
        apply measure_iUnion_le _ |>.trans
        apply ENNReal.tsum_le_tsum
        intro n
        exact (hη (k + n) (hk.trans (Nat.le_add_right k n))).trans
          (ENNReal.ofReal_le_ofReal (by
            rw [show B * Real.exp (-t * (n : ℝ)) =
              C * (Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))) *
                Real.exp (-t * (n : ℝ))) by dsimp [B]; ring]
            exact mul_le_mul_of_nonneg_left (fixed_depth_tail_summand hc k n) hC))
      _ = ENNReal.ofReal (B * S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hB (Real.exp_nonneg _))
          (hs.mul_left B), tsum_mul_left]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        dsimp only [B]
        rw [mul_right_comm C]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
          (Real.exp_nonneg _))
  · calc
      _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hpow : (3 : ℝ) ^ (c * (k : ℝ)) ≤ (3 : ℝ) ^ (c * (k₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_of_not_ge hk)) hc.le)
        have h := Real.exp_le_exp.mpr (show 0 ≤ c * (3 : ℝ) ^ (c * (k₀ : ℝ)) +
              -c * (3 : ℝ) ^ (c * (k : ℝ)) by
          linarith only [mul_le_mul_of_nonneg_left hpow hc.le,
            neg_mul c ((3 : ℝ) ^ (c * (k : ℝ)))])
        rw [Real.exp_zero, Real.exp_add] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hC hS))
          (Real.exp_nonneg _)))

end SpontaneousStochasticity.Fixed
