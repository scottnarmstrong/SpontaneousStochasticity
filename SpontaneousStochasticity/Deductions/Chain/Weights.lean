module

public import SpontaneousStochasticity.Gauss.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import SpontaneousStochasticity.Threshold.Smallness
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summable derivative allowances and the weighted failure series of Lemma 9.6 -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Gauss Threshold Real
open scoped ENNReal

noncomputable section

/-- Number of preceding cubes omitted at shell n. -/
def reach (d n : ℕ) : ℕ := ⌈16 * √d * (3 : ℝ)^n⌉₊

/-- Bound for the probability of failure at one cube and level. -/
def failureBound (b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * exp (-(b * (3 : ℝ) ^ (3 / 2 * (n : ℝ)))))

private theorem exp_neg_one_half : exp (-1) ≤ 1 / 2 := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (1 : ℝ)])

private theorem cost_le (d n : ℕ) {b : ℝ} (hb : 16 * √d + 4 ≤ b) :
    -(b * (3 : ℝ) ^ (3 / 2 * (n : ℝ))) + reach d n ≤ -3 + n * (-1 : ℝ) := by
  have hn : (n : ℝ) + 1 ≤ (3 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) n]
  have hw : (3 : ℝ)^n ≤ (3 : ℝ) ^ (3 / 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have he : (reach d n : ℝ) < 16 * √d * 3^n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h := mul_le_mul hb hw (by positivity) ((by positivity : 0 ≤ 16 * √d + 4).trans hb)
  linarith only [he, h, hn, Nat.cast_nonneg (α := ℝ) n]

/-- At sufficiently large decay rate the weighted sum is at most 1 − exp(−1).
A geometric majorant works uniformly over the entire range of rates. -/
theorem weighted_sum (d : ℕ) {b : ℝ} (hb : 16 * √d + 4 ≤ b) :
    (∑' n, failureBound b n * ENNReal.ofReal (exp (reach d n))) ≤
      ENNReal.ofReal (1 - exp (-1)) := by
  have he : exp (-3) ≤ 1 / 8 := by
    rw [show (-3 : ℝ) = (3 : ℕ) * (-1 : ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_half 3).trans (by norm_num)
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1/4 * (1/2 : ℝ)^n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      unfold failureBound
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cost_le d n hb))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      rw [exp_add, exp_nat_mul, ← mul_assoc]
      exact mul_le_mul (by linarith only [he])
        (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_half _) (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
      exact ENNReal.ofReal_le_ofReal (by linarith only [exp_neg_one_half])

/-- The factor 3 to the power −n/8 has a finite sum. Choose a so that
the total allowance is exactly the prescribed injection constant. -/
theorem allowance {inj : ℝ} (hi : 0 < inj) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t →
      (∑' n : ℕ, ENNReal.ofReal (a * t * (3 : ℝ) ^ (-(n : ℝ) / 8))) =
        ENNReal.ofReal (inj * t) := by
  let ρ := (3 : ℝ) ^ (-1 / 8 : ℝ)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hl : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let a := inj * (1 - ρ)
  have ha := mul_pos hi (sub_pos.mpr hl)
  refine ⟨a, ha, fun t ht => ?_⟩
  have hpow (n : ℕ) : (3 : ℝ) ^ (-(n : ℝ) / 8) = ρ ^ n := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  simp_rw [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (mul_nonneg ha.le ht)
      (pow_nonneg hp.le _)) ((summable_geometric_of_lt_one hp.le hl).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one hp.le hl]
  congr 1
  field_simp [ne_of_gt (sub_pos.mpr hl)]

/-- Common rate after including the low-shell estimate at zero. -/
def rate (c a ε γ : ℝ) := min c (a^2) * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ)

/-- The cutoff enforces both the unit lower threshold for the shell tail
and the decay rate needed for the recurrence. -/
theorem rate_cutoff (d : ℕ) {c a ε : ℝ} (hc : 0 < c) (ha : 0 < a) (he : 0 < ε) :
    ∃ g : Set.Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ ∧ γ ≤ g.1 →
      1 ≤ a * ε * (√γ)⁻¹ ∧ 16 * √d + 4 ≤ rate c a ε γ := by
  let u := min c (a^2) * ε^2
  have hu : 0 < u := mul_pos (lt_min hc (by positivity)) (by positivity)
  obtain ⟨g, hg, h⟩ := exists_exitThresholdRate_ge ((16 * √d + 4) / u) (by positivity)
  refine ⟨⟨min (1/32) (min g ((a*ε)^2)), lt_min (by norm_num)
    (lt_min hg (by positivity)), min_le_left _ _⟩, ?_⟩
  rintro γ ⟨hp, hl⟩
  have ⟨hg', hs⟩ := le_min_iff.mp (hl.trans (min_le_right _ _))
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hp), one_mul]
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity))
  · have hh := (div_le_iff₀ hu).mp (h γ hp hg')
    rw [mul_comm (exitThresholdRate γ), exitThresholdRate, ← mul_assoc] at hh
    exact hh

end

end SpontaneousStochasticity.Deductions.Chain
