module

public import SpontaneousStochasticity.Endpoint.WeightedSum
import SpontaneousStochasticity.Endpoint.Young
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Basic

/-! # Quantitative weighted Young inequality for the endpoint kernel -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory Endpoint
open scoped ENNReal

noncomputable section

def major (γ : ℝ) (i : ℤ) := (1 + (i.natAbs : ℝ)) * ((2 : ℝ) ^ (-γ / 2)) ^ i.natAbs

theorem major_sum {γ : ℝ} (hg : 0 < γ) : Summable (major γ) := by
  let r := (2 : ℝ) ^ (-γ / 2)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (by unfold r; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable (fun l : ℕ => (1 + (l : ℝ)) * r ^ l) := by
    simpa only [add_mul, one_mul, pow_one] using
      (summable_geometric_of_norm_lt_one hr).add (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  apply Equiv.intEquivNatSumNat.symm.summable_iff.mp
  apply Summable.sum
  · exact hs
  · exact (summable_nat_add_iff 1).mpr hs

def wt (l : ℕ) := (1 + (l : ℝ)) ^ (-1 / 4 : ℝ)

theorem wt_sq (l : ℕ) : wt l ^ 2 = (Real.sqrt (1 + (l : ℝ)))⁻¹ := by
  unfold wt
  rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

theorem lag_weight (γ : ℝ) (n l : ℕ) :
    wt n * endpointKernel γ (endpointLag n l) ≤ major γ ((n : ℤ) - l) * wt l := by
  let k := endpointLag n l
  have hk : l ≤ n + k := by unfold k endpointLag; omega
  have h : 1 + (l : ℝ) ≤ (1 + (n : ℝ)) * (1 + (k : ℝ)) := by
    have hx : (l : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast hk
    nlinarith [show 0 ≤ (n : ℝ) * k by positivity]
  have hw : wt n ≤ Real.sqrt (1 + (k : ℝ)) * wt l := by
    apply le_of_sq_le_sq _ (by unfold wt; positivity)
    rw [mul_pow, wt_sq, wt_sq, Real.sq_sqrt (by positivity), ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    have ht := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by positivity)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (by simp))) (by positivity))
  let r := ((2 : ℝ) ^ (-γ / 2)) ^ k
  have hr : (2 : ℝ) ^ (-γ * (k : ℝ) / 2) = r := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  change wt n * (Real.sqrt (1 + (k : ℝ)) * 2 ^ (-γ * (k : ℝ) / 2)) ≤
    (1 + (k : ℝ)) * r * wt l
  rw [hr]
  refine (mul_le_mul_of_nonneg_right hw (by unfold r; positivity)).trans_eq ?_
  rw [show ∀ x y z : ℝ, x * y * (x * z) = x ^ 2 * z * y by intros; ring,
    Real.sq_sqrt (by positivity)]

theorem major_pos (γ : ℝ) (i : ℤ) : 0 ≤ major γ i := by unfold major; positivity

@[expose] def envelope (γ : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑' l, endpointKernel γ (endpointLag n l) * a l

/-- The weighted convolution bound retains a constant independent of the input sequence. -/
theorem young_energy {γ : ℝ} (hg : 0 < γ) (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l)
    (hs : Summable (fun l => a l ^ 2 / Real.sqrt (1 + (l : ℝ)))) :
    (∑' n, envelope γ a n ^ 2 / Real.sqrt (1 + (n : ℝ))) ≤
      (∑' i : ℤ, major γ i) ^ 2 * ∑' l, a l ^ 2 / Real.sqrt (1 + (l : ℝ)) := by
  obtain ⟨hr, ht⟩ := summable_endpoint_weighted_convolution hg a ha hs
  let k := fun n l : ℕ => ENNReal.ofReal (major γ ((n : ℤ) - l))
  let f := fun l => ENNReal.ofReal (wt l * a l)
  let K := ∑' i, ENNReal.ofReal (major γ i)
  have he (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
      (hs' : Summable (fun i => c i ^ 2 / Real.sqrt (1 + (i : ℝ)))) :
      ENNReal.ofReal (∑' i, c i ^ 2 / Real.sqrt (1 + (i : ℝ))) =
        ∑' i, ENNReal.ofReal (wt i * c i) ^ 2 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs']
    apply tsum_congr
    intro i
    have hw : 0 ≤ wt i := by unfold wt; positivity
    rw [← ENNReal.ofReal_pow (mul_nonneg hw (hc i)), mul_pow, wt_sq, div_eq_mul_inv, mul_comm]
  have hk := lintegral_kernel_sq_le (μ := Measure.count) (ν := Measure.count)
    k Measurable.of_discrete f Measurable.of_discrete K (major_sum hg).tsum_ofReal_ne_top
    (fun n => by
      rw [lintegral_count]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun l : ℕ => (n : ℤ) - l) (by intro i j h; simp at h; exact h)
        (fun i => ENNReal.ofReal (major γ i)))
    (fun l => by
      rw [lintegral_count]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun n : ℕ => (n : ℤ) - l) (by intro i j h; simp at h; exact h)
        (fun i => ENNReal.ofReal (major γ i)))
  simp only [lintegral_count] at hk
  have hn (n l : ℕ) : 0 ≤ endpointKernel γ (endpointLag n l) * a l :=
    mul_nonneg (by unfold endpointKernel; positivity) (ha l)
  have hm : 0 ≤ ∑' i, major γ i := tsum_nonneg (major_pos γ)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [he (envelope γ a) (fun n => tsum_nonneg (hn n)) ht, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hm, ENNReal.ofReal_tsum_of_nonneg (major_pos γ) (major_sum hg), he a ha hs]
  refine le_trans (ENNReal.tsum_le_tsum fun n => pow_le_pow_left' ?_ 2) hk
  have hw : 0 ≤ wt n := by unfold wt; positivity
  rw [envelope, ENNReal.ofReal_mul hw, ENNReal.ofReal_tsum_of_nonneg (hn n) (hr n),
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  unfold k f
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (major_pos _ _), ← mul_assoc, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (lag_weight γ n l) (ha l))

end

end SpontaneousStochasticity.Deductions.Commutator
