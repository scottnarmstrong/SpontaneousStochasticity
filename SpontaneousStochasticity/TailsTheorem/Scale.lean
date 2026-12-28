module

public import SpontaneousStochasticity.Interfaces.Exitlimit
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Exitlimit.Centered
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Triadic scales for the fixed-time displacement bounds -/

public section

namespace SpontaneousStochasticity.TailsTheorem

open Interfaces.Exitlimit Set
open scoped NNReal

theorem tails_spreading_length_pos {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    {t : ℝ≥0} (ht : 0 < t) : 0 < inviscidSpreadingLength hg hcstar t :=
  Real.rpow_pos_of_pos
    (mul_pos (Real.sqrt_pos.mpr (div_pos hcstar hg.1)) (show 0 < (t : ℝ) from ht)) _

theorem tails_exponent_bounds {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    2 ≤ (2 - gamma) / (1 - gamma) ∧ (2 - gamma) / (1 - gamma) ≤ 3 := by
  have hp : 0 < 1 - gamma := by linarith only [hg.2]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [hg.1]
  · apply (div_le_iff₀ hp).mpr
    linarith only [hg.2]

/-- The factor in the exit exponent stays uniformly bounded above and below
on the standing gamma range, with bounds depending only on the shell strength. -/
theorem tails_strength_rpow_bounds {cstar gamma : ℝ}
    (hcstar : 0 < cstar) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    min 1 (Real.sqrt cstar) ≤ (Real.sqrt (cstar / gamma)) ^ (gamma / (1 - gamma)) ∧
      (Real.sqrt (cstar / gamma)) ^ (gamma / (1 - gamma)) ≤
        max 1 (Real.sqrt cstar) * Real.exp 1 := by
  let a := gamma / (1 - gamma)
  have hg1 : gamma ≤ 1 := by linarith only [hg.2]
  have hg2 : gamma ≤ 1 - gamma := by linarith only [hg.2]
  have hm : 0 < 1 - gamma := by linarith only [hg.2]
  have ha : 0 ≤ a := (div_pos hg.1 hm).le
  have ha1 : a ≤ 1 := (div_le_one hm).mpr hg2
  have hs : 0 < Real.sqrt cstar := Real.sqrt_pos.mpr hcstar
  have hone : 1 ≤ (Real.sqrt gamma)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.mpr hg.1)).mpr
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg1)
  have hlog : Real.log gamma * gamma ≥ -1 := by
    have h := abs_lt.mp (Real.abs_log_mul_self_lt gamma hg.1 hg1)
    exact h.1.le
  have hcalc : Real.log ((Real.sqrt gamma)⁻¹) * a =
      -(Real.log gamma * gamma) / (2 * (1 - gamma)) := by
    rw [Real.log_inv, Real.log_sqrt hg.1.le]
    dsimp only [a]
    field_simp [hm.ne']
  have hden : 1 ≤ 2 * (1 - gamma) := by linarith only [hg.2]
  have hu : ((Real.sqrt gamma)⁻¹) ^ a ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hg.1)), hcalc, Real.exp_le_exp]
    exact (div_le_one (by positivity)).mpr (by linarith only [hlog, hden])
  have hsl : min 1 (Real.sqrt cstar) ≤ (Real.sqrt cstar) ^ a := by
    by_cases h : Real.sqrt cstar < 1
    · rw [min_eq_right h.le]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs h.le ha1
    · rw [min_eq_left (le_of_not_gt h), ← Real.rpow_zero (Real.sqrt cstar)]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_gt h) ha
  have hsu : (Real.sqrt cstar) ^ a ≤ max 1 (Real.sqrt cstar) := by
    by_cases h : Real.sqrt cstar < 1
    · rw [max_eq_left h.le, ← Real.rpow_zero (Real.sqrt cstar)]
      exact Real.rpow_le_rpow_of_exponent_ge hs h.le ha
    · rw [max_eq_right (le_of_not_gt h)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_gt h) ha1
  change _ ≤ (Real.sqrt (cstar / gamma)) ^ a ∧ _
  rw [Real.sqrt_div hcstar.le, div_eq_mul_inv,
    Real.mul_rpow hs.le (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact ⟨hsl.trans (le_mul_of_one_le_right (Real.rpow_nonneg hs.le _) (Real.one_le_rpow hone ha)),
    mul_le_mul hsu hu (Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _) (by positivity)⟩

/-- At the triadic scale immediately below the requested displacement, the exit
exponent is bounded above and below by fixed multiples of the tail power. -/
theorem tails_triadic_scale {d : ℕ} (hd : 2 ≤ d) {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    {t : ℝ≥0} (ht : 0 < t) {r : ℝ} (hr : 0 < r) :
    let R := inviscidSpreadingLength hg hcstar t
    let q := (2 - gamma) / (1 - gamma)
    let k := min 1 (Real.sqrt cstar) * (1 / (3 * Real.sqrt d)) ^ (3 : ℝ)
    let K := max 1 (Real.sqrt cstar) * Real.exp 1
    ∃ m : ℤ, Real.sqrt d * (3 : ℝ) ^ m ≤ r * R ∧
      r * R < 3 * (Real.sqrt d * (3 : ℝ) ^ m) ∧
      k * r ^ q ≤ inviscidExitExponent cstar gamma m t ∧
      inviscidExitExponent cstar gamma m t ≤ K * r ^ q := by
  intro R q k K
  have hR : 0 < R := tails_spreading_length_pos hg hcstar ht
  have hd1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d from (by omega)))
  have hs : 0 < Real.sqrt (d : ℝ) := zero_lt_one.trans_le hd1
  have hq : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans (tails_exponent_bounds hg).1
  have hq3 : q ≤ 3 := (tails_exponent_bounds hg).2
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow (div_pos (mul_pos hr hR) hs) (by norm_num : (1 : ℝ) < 3)
  have hl := (le_div_iff₀ hs).mp hm.1
  have hu := (div_lt_iff₀ hs).mp hm.2
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hu
  have hu' : r * R < 3 * (Real.sqrt d * (3 : ℝ) ^ m) := by
    calc
      r * R < ((3 : ℝ) ^ m * 3) * Real.sqrt d := hu
      _ = _ := by ring
  have h3 : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
  have hlbase : (1 / (3 * Real.sqrt d)) * r ≤ (3 : ℝ) ^ m / R := by
    apply (le_div_iff₀ hR).mpr
    rw [mul_assoc, one_div, mul_comm (3 * Real.sqrt (d : ℝ))⁻¹,
      ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hu'])
  have hubase : (3 : ℝ) ^ m / R ≤ r := by
    apply (div_le_iff₀ hR).mpr
    exact (le_mul_of_one_le_left h3.le hd1).trans (by simpa only [mul_comm] using hl)
  have hbase : 0 < 1 / (3 * Real.sqrt (d : ℝ)) := by positivity
  have hbase1 : 1 / (3 * Real.sqrt (d : ℝ)) < 1 := (div_lt_one (by positivity)).mpr
    (by linarith only [hd1])
  have hlow := Real.rpow_le_rpow (mul_nonneg hbase.le hr.le) hlbase hq
  rw [Real.mul_rpow hbase.le hr.le] at hlow
  have hlpow := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hbase hbase1.le hq3) (Real.rpow_nonneg hr.le q)).trans hlow
  obtain ⟨hstrength, hstrength'⟩ := tails_strength_rpow_bounds hcstar hg
  refine ⟨m, by simpa only [mul_comm] using hl, hu', ?_, ?_⟩
  · rw [Exitlimit.inviscidExitExponent_eq_spreadingLength hg hcstar m ht]
    dsimp only [k]
    rw [mul_assoc]
    exact mul_le_mul hstrength hlpow (by positivity) (by positivity)
  · rw [Exitlimit.inviscidExitExponent_eq_spreadingLength hg hcstar m ht]
    exact mul_le_mul hstrength' (Real.rpow_le_rpow (div_nonneg h3.le hR.le) hubase hq)
      (by positivity) (by positivity)

end SpontaneousStochasticity.TailsTheorem
