module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Complete triadic blocks and their exponential decay -/

public section

namespace SpontaneousStochasticity.Iterate

/-- The number of complete blocks counts back to an active scale whenever
at least one block fits. -/
theorem rate_completeBlocks {a m h : ℤ} (hh : 0 < h) :
    let N : ℤ := ⌊(max (m - a) 0 : ℤ) / (h : ℝ)⌋
    0 ≤ N ∧ (0 < N → a ≤ m - h * N) := by
  intro N
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (div_nonneg
    (by exact_mod_cast (le_max_right (m - a) (0 : ℤ))) hh'.le)
  refine ⟨hN, fun hp => ?_⟩
  have hm : a ≤ m := by
    by_contra! h
    have hz : N = 0 := by
      dsimp only [N]
      rw [max_eq_right (by omega), Int.cast_zero, zero_div, Int.floor_zero]
    omega
  have hb : (N : ℝ) * (h : ℝ) ≤ ((m - a : ℤ) : ℝ) := by
    apply (le_div_iff₀ hh').mp
    dsimp only [N]
    rw [max_eq_left (sub_nonneg.mpr hm)]
    exact Int.floor_le _
  have hb' : N * h ≤ m - a := by exact_mod_cast hb
  rw [mul_comm] at hb'
  omega

/-- With the source block width, the floor costs at most one block in the
exponential estimate. -/
theorem rate_block_decay {gamma cb : ℝ} (hg : 0 < gamma) (hg₁ : gamma ≤ 1 / 32)
    (hc : 0 < cb) (hc₁ : cb ≤ 1) {h : ℤ} (hh : 0 < h)
    (hhg : (h : ℝ) ≤ (Real.sqrt gamma)⁻¹) (a m : ℤ) :
    let L : ℝ := (max (m - a) 0 : ℤ)
    let N : ℤ := ⌊L / (h : ℝ)⌋
    2 * (1 - cb * Real.sqrt gamma) ^ N ≤
      2 * Real.exp cb * (3 : ℝ) ^ (-(cb / Real.log 3) * gamma * L) := by
  intro L N
  let g := Real.sqrt gamma
  have hg₀ : 0 < g := Real.sqrt_pos.2 hg
  have hgg : g ^ 2 = gamma := Real.sq_sqrt hg.le
  have hg_le : g ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by linarith only [hg₁]⟩
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact_mod_cast (le_max_right (m - a) (0 : ℤ))
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (div_nonneg hL hh'.le)
  have hfloor : L / (h : ℝ) < (N : ℝ) + 1 := Int.lt_floor_add_one _
  have hwidth : (h : ℝ) * g ≤ 1 := by
    apply (le_div_iff₀ hg₀).mp
    simpa only [one_div] using hhg
  have hLg : L * g ≤ L / (h : ℝ) := by
    apply (le_div_iff₀ hh').mpr
    rw [mul_assoc, mul_comm g]
    exact mul_le_of_le_one_right hL hwidth
  have hLg' := mul_le_mul_of_nonneg_right (hLg.trans hfloor.le) hg₀.le
  have hrate : gamma * L - g ≤ g * (N : ℝ) := by
    calc
      _ = (L * g) * g - g := by rw [← hgg]; ring
      _ ≤ _ := by linarith only [hLg']
  have hbase : 0 ≤ 1 - cb * g := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hc₁ hg₀.le).trans (by simpa only [one_mul] using hg_le))
  have hq : (1 - cb * g) ^ N ≤ Real.exp (-(cb * g) * (N : ℝ)) := by
    rw [← Int.toNat_of_nonneg hN, zpow_natCast, Int.cast_natCast, mul_comm (-(cb * g)), Real.exp_nat_mul]
    exact pow_le_pow_left₀ hbase (by
      simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(cb * g))) _
  have hexp : -(cb * g) * (N : ℝ) ≤ cb + (-(cb / Real.log 3) * gamma * L) * Real.log 3 := by
    have hlog : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show -(cb / Real.log 3) * gamma * L * Real.log 3 = -cb * (gamma * L) by
      field_simp]
    have hb := mul_le_mul_of_nonneg_left hrate hc.le
    linarith only [hb, mul_le_mul_of_nonneg_left hg_le hc.le]
  calc
    _ ≤ 2 * Real.exp (-(cb * g) * (N : ℝ)) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        ← Real.exp_add, mul_comm (Real.log 3)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

end SpontaneousStochasticity.Iterate
