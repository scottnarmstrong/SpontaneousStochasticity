module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The probability recurrence for prefixes with different separation lengths -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*}

/-- No failure at any level in the first k cubes. -/
def clear (B : ℕ → ℕ → Set Ω) (k : ℕ) : Set Ω := {w | ∀ i < k, ∀ n, w ∉ B i n}

variable [MeasurableSpace Ω] (μ : Measure Ω)
  (B : ℕ → ℕ → Set Ω) (r : ℕ → ℕ) (p : ℕ → ℝ≥0∞)

/-- The mass lost at the next cube is bounded by the sum of the failure
probabilities times the masses of the corresponding remote prefixes. -/
theorem prefix_recurrence
    (hb : ∀ i n, μ (B i n) ≤ p n)
    (hi : ∀ i n, μ (B i n ∩ clear B (i - r n)) = μ (B i n) * μ (clear B (i - r n)))
    (k : ℕ) :
    μ (clear B k) ≤ μ (clear B (k+1)) + ∑' n, p n * μ (clear B (k - r n)) := by
  let E (n : ℕ) := B k n ∩ clear B (k - r n)
  have hs : clear B k ⊆ clear B (k+1) ∪ ⋃ n, E n := by
    intro w hw
    by_cases h : ∀ n, w ∉ B k n
    · left
      intro i hil
      rcases Nat.lt_succ_iff.mp hil |>.eq_or_lt with rfl | hl
      · exact h
      · exact hw i hl
    · push Not at h
      obtain ⟨n, hn⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨n, hn, fun i h' => hw i (by omega)⟩)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [show μ (E n) = _ from hi k n]
  exact mul_le_mul_left (hb k n) _

private theorem past_le (q : ℕ → ℝ≥0∞) (k : ℕ)
    (h : ∀ i < k, ENNReal.ofReal (Real.exp (-1)) * q i ≤ q (i+1)) (l : ℕ) :
    q (k - l) ≤ ENNReal.ofReal (Real.exp l) * q k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have step : q (k - (l+1)) ≤ ENNReal.ofReal (Real.exp 1) * q (k-l) := by
      by_cases hl : l < k
      · have hh := h (k - (l+1)) (by omega)
        rw [show k - (l+1) + 1 = k-l by omega] at hh
        refine le_trans ?_ (mul_le_mul_right hh (ENNReal.ofReal (Real.exp 1)))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ l+1), Nat.sub_eq_zero_of_le (by omega : k ≤ l)]
        exact le_mul_of_one_le_left' (by simp [Real.one_le_exp_iff])
    refine step.trans ((mul_le_mul_right ih _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      Nat.cast_succ, add_comm (1 : ℝ)]

private theorem one_step (q : ℕ → ℝ≥0∞) (hf : ∀ k, q k ≠ ⊤)
    (hs : (∑' n, p n * ENNReal.ofReal (Real.exp (r n))) ≤ ENNReal.ofReal (1 - Real.exp (-1)))
    (hr : ∀ k, q k ≤ q (k+1) + ∑' n, p n * q (k - r n))
    (k : ℕ) : ENNReal.ofReal (Real.exp (-1)) * q k ≤ q (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let b := ENNReal.ofReal (1 - Real.exp (-1))
    have ht : (∑' n, p n * q (k - r n)) ≤ b * q k := by
      refine le_trans ?_ (mul_le_mul_left hs (q k))
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [mul_assoc]
      exact mul_le_mul_right (past_le q k ih (r n)) _
    apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
      (show b ≠ ⊤ from ENNReal.ofReal_ne_top) (hf k))).mp
    rw [← add_mul, show ENNReal.ofReal (Real.exp (-1)) + b = 1 by
      unfold b
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))]
      simp, one_mul]
    exact (hr k).trans (add_le_add le_rfl ht)

variable [IsProbabilityMeasure μ]

/-- Lemma 9.6. A uniform bound on the weighted sum of failure probabilities
gives an exponential lower bound on every prefix. -/
theorem clear_probability
    (hb : ∀ i n, μ (B i n) ≤ p n)
    (hi : ∀ i n, μ (B i n ∩ clear B (i - r n)) = μ (B i n) * μ (clear B (i - r n)))
    (hs : (∑' n, p n * ENNReal.ofReal (Real.exp (r n))) ≤ ENNReal.ofReal (1 - Real.exp (-1)))
    (N : ℕ) : ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤ μ (clear B N) := by
  induction N with
  | zero => simp [clear]
  | succ k ih =>
    refine le_trans ?_ (one_step r p (fun i => μ (clear B i)) (fun _ => measure_ne_top _ _)
      hs (prefix_recurrence μ B r p hb hi) k)
    rw [Nat.cast_succ, neg_add_rev, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right ih _

end SpontaneousStochasticity.Deductions.Chain
