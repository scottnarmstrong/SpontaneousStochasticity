module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import SpontaneousStochasticity.Closed.DyadicTails
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Weighted dyadic oscillations and the rate between arbitrary viscosities -/

public section

namespace SpontaneousStochasticity.UniformRates.UnitCauchy

open MeasureTheory Set
open scoped ENNReal

/-- Upper endpoint of the nth dyadic interval of viscosities. -/
@[expose] noncomputable def endpoint (n : ℕ) : Ioi (0 : ℝ) :=
  ⟨((1 : ℝ) / 2) ^ n, show 0 < ((1 : ℝ) / 2) ^ n by positivity⟩

private lemma endpoint_anti : Antitone (fun n => (endpoint n).1) :=
  pow_right_anti₀ (by norm_num) (by norm_num)

lemma endpoint_le_one (n : ℕ) : (endpoint n).1 ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma endpoint_succ (n : ℕ) : (endpoint (n + 1)).1 = (endpoint n).1 / 2 := by
  simp only [endpoint, pow_succ, div_eq_mul_inv, one_mul]

/-- At the shared endpoint of two intervals choose the one to its left. -/
private lemma exists_interval (ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ 1) :
    ∃ i : ℕ, (endpoint (i + 1)).1 < ν.1 ∧ ν.1 ≤ (endpoint i).1 :=
  exists_nat_pow_near_of_lt_one ν.2 hν (by norm_num) (by norm_num)

/-- A finite chain with one oscillation for each interval, including
the two intervals containing the endpoints. -/
private lemma finite_chain (u : Ioi (0 : ℝ) → ℝ) (s : ℕ → ℝ≥0∞)
    (hosc : ∀ n (a b : Ioi (0 : ℝ)),
      a.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1 →
      b.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1 →
      ENNReal.ofReal |u a - u b| ≤ s n)
    {i j : ℕ} (hij : i ≤ j) (μ ν : Ioi (0 : ℝ))
    (hμ : μ.1 ∈ Icc (endpoint (j+1)).1 (endpoint j).1)
    (hν : ν.1 ∈ Icc (endpoint (i+1)).1 (endpoint i).1) :
    ENNReal.ofReal |u μ - u ν| ≤ ∑ n ∈ Finset.Ico i (j+1), s n := by
  induction j, hij using Nat.le_induction generalizing μ with
  | base =>
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact hosc i μ ν hμ hν
  | succ j hij ih =>
    let t := endpoint (j+1)
    have h₁ := hosc (j+1) μ t hμ ⟨endpoint_anti (Nat.le_succ _), le_rfl⟩
    have h₂ := ih t ⟨le_rfl, endpoint_anti j.le_succ⟩
    rw [Finset.sum_Ico_succ_top (hij.trans j.le_succ), add_comm]
    refine le_trans (ENNReal.ofReal_le_ofReal (abs_sub_le (u μ) (u t) (u ν))) ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add h₁ h₂

/-- Weight the oscillation by the inverse pth power of the upper endpoint. -/
@[expose] noncomputable def weighted (p : ℝ) (s : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((endpoint n).1 ^ (-p)) * s n

private lemma sum_chain_le {p : ℝ} (hp : 0 < p) (s : ℕ → ℝ≥0∞) (i j : ℕ) :
    ∑ n ∈ Finset.Ico i (j+1), s n ≤
      ENNReal.ofReal ((endpoint i).1 ^ p) * ∑' n, weighted p s n := by
  refine le_trans ?_ (mul_le_mul_right (ENNReal.sum_le_tsum (Finset.Ico i (j+1))) _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (endpoint n).2
  have hle := Real.rpow_le_rpow hn'.le (endpoint_anti (Finset.mem_Ico.mp hn).1) hp.le
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) (weighted p s n))
  unfold weighted
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn'.le _),
    ← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Proposition 7.3. The weighted series bounds the oscillation between
any two ordered viscosities by twice its value times the larger viscosity
raised to the target exponent. -/
theorem oscillation_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (u : Ioi (0 : ℝ) → ℝ) (s : ℕ → ℝ≥0∞)
    (hosc : ∀ n (a b : Ioi (0 : ℝ)),
      a.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1 →
      b.1 ∈ Icc (endpoint (n+1)).1 (endpoint n).1 →
      ENNReal.ofReal |u a - u b| ≤ s n)
    (μ ν : Ioi (0 : ℝ)) (hμν : μ ≤ ν) (hν : ν.1 ≤ 1) :
    ENNReal.ofReal |u μ - u ν| ≤
      ENNReal.ofReal (2 * ν.1 ^ p) * ∑' n, weighted p s n := by
  obtain ⟨i, hi, hi'⟩ := exists_interval ν hν
  obtain ⟨j, hj, hj'⟩ := exists_interval μ (le_trans hμν hν)
  have hij : i ≤ j := by
    refine le_of_not_gt fun h => hj.not_ge ?_
    exact le_trans hμν (hi'.trans (endpoint_anti h))
  refine (finite_chain u s hosc hij μ ν ⟨hj.le, hj'⟩ ⟨hi.le, hi'⟩).trans
    ((sum_chain_le hp s i j).trans ?_)
  rw [endpoint_succ, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm] at hi
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (endpoint i).2.le hi.le hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) ν.2.le]
  have htwo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp₁.le
  rw [Real.rpow_one] at htwo
  exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg ν.2.le _)

/-- If the expected oscillations decay with exponent q, their weighted
sum is finite on a measurable full event for each p strictly below q. -/
theorem weighted_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (s n))
    {p q C : ℝ} (hpq : p < q) (hC : 0 < C)
    (hs : ∀ n, (∫⁻ j, s n j ∂P) ≤ ENNReal.ofReal (C * (endpoint n).1 ^ q)) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ j ∈ E, (∑' n, weighted p (fun k => s k j) n) ≠ ⊤ := by
  let r := ((1 : ℝ) / 2) ^ (q - p)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hpq)
  have hsum : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr hr₁).mul_left C
  apply Closed.closed_dyadicSummabilityEvent P
    (fun n j => weighted p (fun k => s k j) n) (fun n => measurable_const.mul (hm n))
  suffices (∑' n, ∫⁻ j, weighted p (fun k => s k j) n ∂P) ≤
      ∑' n : ℕ, ENNReal.ofReal (C * r ^ n) by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC.le (pow_nonneg hr n))
      hsum] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  apply ENNReal.tsum_le_tsum
  intro n
  unfold weighted
  rw [lintegral_const_mul _ (hm n)]
  refine (mul_le_mul_right (hs n) _).trans ?_
  have hn : 0 < (endpoint n).1 := (endpoint n).2
  have he : r ^ n = (endpoint n).1 ^ (q - p) :=
    Real.rpow_pow_comm (by norm_num) _ _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), he, sub_eq_add_neg,
    Real.rpow_add hn, mul_comm ((endpoint n).1 ^ (-p)), mul_assoc]

end SpontaneousStochasticity.UniformRates.UnitCauchy
