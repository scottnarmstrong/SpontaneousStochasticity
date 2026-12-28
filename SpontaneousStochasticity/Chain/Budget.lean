module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Algsuperdiff.Section5.Support.IntrinsicScale
import SpontaneousStochasticity.Threshold.Smallness

/-! # The failure-probability budget for the comparison chain -/

public section

namespace SpontaneousStochasticity.Chain

/-- The probability budget for failure of the low shells' test at a unit cube. -/
@[expose] noncomputable def chainLevelZeroFailure (gamma c a eps : ℝ) : ℝ :=
  Real.exp (-(c * eps ^ 2 * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ))) +
    Real.exp (-(a ^ 2 * eps ^ 2 * gamma⁻¹))

/-- The probability budget for failure of the test on a cover cube at shell level (l ≥ 1). -/
@[expose] noncomputable def chainLargeShellFailure (gamma a eps : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-(a ^ 2 * eps ^ 2 * gamma⁻¹ * (3 : ℝ) ^ ((7 / 4 - 2 * gamma) * (l : ℝ))))

private theorem chain_budget_decay (d : ℕ) (hd : 2 ≤ d) (c a C eps : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hC : 0 < C) (he : 0 < eps) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ g →
      C * Real.sqrt gamma * (1 + |Real.log gamma|) ^ (7 / 2 : ℝ) ≤ eps ∧
      1 ≤ a * eps * (Real.sqrt gamma)⁻¹ ∧
      chainLevelZeroFailure gamma c a eps ≤ 1 / (128 * Real.sqrt d) ∧
      (∀ l : ℕ, 1 ≤ l → chainLargeShellFailure gamma a eps l ≤ 1 / (128 * Real.sqrt d)) ∧
      Summable (fun l : ℕ => chainLargeShellFailure gamma a eps (l + 1)) ∧
      4 * chainLevelZeroFailure gamma c a eps +
        16 * (∑' l : ℕ, chainLargeShellFailure gamma a eps (l + 1)) ≤ 1 := by
  let Q : ℝ := 256 * (1 + Real.sqrt d)
  let B := Real.log Q
  have hQ : 2 ≤ Q := by dsimp only [Q]; linarith only [Real.sqrt_nonneg (d : ℝ)]
  have hQp : 0 < Q := by linarith only [hQ]
  have hB : 0 < B := Real.log_pos (by linarith only [hQ])
  have hB2 : Real.log 2 ≤ B := Real.log_le_log (by norm_num) hQ
  have hQe : Real.exp (-B) = Q⁻¹ := by rw [Real.exp_neg, show B = Real.log Q from rfl, Real.exp_log hQp]
  obtain ⟨g₁, hg₁, hfloor⟩ :=
    Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
      (K := C * (2 : ℝ) ^ (7 / 2 : ℝ)) (q := 7 / 2) (eps := eps)
      (by positivity) (by norm_num) he
  obtain ⟨g₂, hg₂, hrate⟩ :=
    Threshold.exists_exitThresholdRate_ge (B / (c * eps ^ 2)) (by positivity)
  let g₃ := a ^ 2 * eps ^ 2 / max 1 B
  have hg₃ : 0 < g₃ := div_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨min (1 / 32) (min g₁ (min g₂ g₃)), lt_min (by norm_num)
    (lt_min hg₁ (lt_min hg₂ hg₃)), min_le_left _ _, ?_⟩
  intro gamma hp hg
  have hg32 := hg.trans (min_le_left _ _)
  have hg' := hg.trans (min_le_right _ _)
  have hlog := Algsuperdiff.Section5.Support.one_le_abs_log hp
    (hg32.trans (by norm_num : (1 / 32 : ℝ) ≤ 1 / 4))
  have hΛ : 1 + |Real.log gamma| ≤ 2 * |Real.log gamma| := by linarith only [hlog]
  have hfloor' := hfloor gamma hp (hg'.trans (min_le_left _ _))
  have hlow : C * Real.sqrt gamma * (1 + |Real.log gamma|) ^ (7 / 2 : ℝ) ≤ eps := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hΛ (by norm_num))
      (by positivity : 0 ≤ C * Real.sqrt gamma)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)]
    calc
      _ = C * (2 : ℝ) ^ (7 / 2 : ℝ) * (Real.sqrt gamma * |Real.log gamma| ^ (7 / 2 : ℝ)) := by ring
      _ ≤ eps := hfloor'
  have hg₂' := hg'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃' := hg'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : max 1 B ≤ a ^ 2 * eps ^ 2 * gamma⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hp).mpr
      (by simpa only [mul_comm (max 1 B)] using
        (le_div_iff₀ (zero_lt_one.trans_le (le_max_left 1 B))).mp hg₃')
  have hunit : 1 ≤ a * eps * (Real.sqrt gamma)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hp), one_mul]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]
    have h : (1 : ℝ) ≤ (a ^ 2 * eps ^ 2) / gamma := by
      rw [div_eq_mul_inv]
      exact (le_max_left 1 B).trans hsmall
    simpa only [one_mul] using (le_div_iff₀ hp).mp h
  have hbase : B ≤ c * eps ^ 2 * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) := by
    have h := (div_le_iff₀ (by positivity : 0 < c * eps ^ 2)).mp (hrate gamma hp hg₂')
    rw [Threshold.exitThresholdRate] at h
    calc
      B ≤ _ := h
      _ = _ := by ring
  have hzero : chainLevelZeroFailure gamma c a eps ≤ 2 * Q⁻¹ := by
    rw [chainLevelZeroFailure, two_mul, ← hQe]
    exact add_le_add (Real.exp_le_exp.mpr (neg_le_neg hbase))
      (Real.exp_le_exp.mpr (neg_le_neg ((le_max_right 1 B).trans hsmall)))
  have hlarge (l : ℕ) : chainLargeShellFailure gamma a eps (l + 1) ≤ Q⁻¹ * (1 / 2 : ℝ) ^ l := by
    have hl : (l : ℝ) + 1 ≤ (3 : ℝ) ^ (l + 1) := by
      have hh := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) (l + 1)
      norm_num only [Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] at hh
      linarith only [hh, Nat.cast_nonneg (α := ℝ) l]
    have hr : (3 : ℝ) ^ (l + 1) ≤ (3 : ℝ) ^ ((7 / 4 - 2 * gamma) * ((l + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith only [mul_nonneg (show 0 ≤ 7 / 4 - 2 * gamma - 1 by linarith only [hg32])
        (show 0 ≤ (l : ℝ) + 1 by positivity)]
    rw [chainLargeShellFailure, ← hQe, show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul ((le_max_right 1 B).trans hsmall) (hl.trans hr)
      (by positivity) (by positivity)
    have hi := mul_le_mul_of_nonneg_right hB2 (Nat.cast_nonneg (α := ℝ) l)
    linarith only [hh, hi]
  have hs : Summable (fun l : ℕ => Q⁻¹ * (1 / 2 : ℝ) ^ l) :=
    summable_geometric_two.mul_left _
  have hs' := Summable.of_nonneg_of_le (fun l => (Real.exp_pos _).le) hlarge hs
  have hsum : (∑' l : ℕ, chainLargeShellFailure gamma a eps (l + 1)) ≤ 2 * Q⁻¹ := by
    refine (hs'.tsum_le_tsum hlarge hs).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  have h128 : 2 * Q⁻¹ ≤ 1 / (128 * Real.sqrt d) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ hQp (by positivity : 0 < 128 * Real.sqrt (d : ℝ))]
    dsimp only [Q]
    linarith
  refine ⟨hlow, hunit, hzero.trans h128, ?_, hs', ?_⟩
  · intro l hl
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k + 1 := ⟨l - 1, by omega⟩
    refine (hlarge k).trans (?_ : Q⁻¹ * (1 / 2 : ℝ) ^ k ≤ 2 * Q⁻¹) |>.trans h128
    have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith only [mul_nonneg (inv_nonneg.mpr hQp.le) (sub_nonneg.mpr hk), inv_nonneg.mpr hQp.le]
  · have hh : 40 * Q⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hQp, one_mul]
      dsimp only [Q]
      linarith only [Real.sqrt_nonneg (d : ℝ)]
    linarith only [hsum, hzero, hh]

/-- Choose the geometric budget before the smallness threshold, uniformly in
viscosity, direction, chain length and shell level. -/
theorem chainBudget (d : ℕ) (hd : 2 ≤ d) (c C a₀ eps : ℝ)
    (hc : 0 < c) (hC : 0 < C) (ha₀ : 0 < a₀) (heps : eps ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ a : ℝ, 0 < a ∧
      a * (∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8)) ≤ a₀ ∧
      ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ g →
        C * Real.sqrt gamma * (1 + |Real.log gamma|) ^ (7 / 2 : ℝ) ≤ eps ∧
        1 ≤ a * eps * (Real.sqrt gamma)⁻¹ ∧
        chainLevelZeroFailure gamma c a eps ≤ 1 / (128 * Real.sqrt d) ∧
        (∀ l : ℕ, 1 ≤ l → chainLargeShellFailure gamma a eps l ≤ 1 / (128 * Real.sqrt d)) ∧
        Summable (fun l : ℕ => chainLargeShellFailure gamma a eps (l + 1)) ∧
        4 * chainLevelZeroFailure gamma c a eps +
          16 * (∑' l : ℕ, chainLargeShellFailure gamma a eps (l + 1)) ≤ 1 := by
  let q := (3 : ℝ) ^ (-(1 / 8 : ℝ))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let a := a₀ * (1 - q)
  have ha : 0 < a := mul_pos ha₀ (sub_pos.mpr hq)
  refine ⟨a, ha, ?_, chain_budget_decay d hd c a C eps hc ha hC heps.1⟩
  have he (l : ℕ) : (3 : ℝ) ^ (-(l : ℝ) / 8) = q ^ l := by
    rw [show -(l : ℝ) / 8 = -(1 / 8 : ℝ) * l by ring, Real.rpow_mul_natCast (by norm_num)]
  simp_rw [he]
  rw [tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hq]
  exact le_of_eq (mul_inv_cancel_right₀ (sub_pos.mpr hq).ne' _)

end SpontaneousStochasticity.Chain
