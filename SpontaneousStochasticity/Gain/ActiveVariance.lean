module

public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Active-scale upper-block variance -/

public section

namespace SpontaneousStochasticity.Gain

/-- Squared viscosity inequality above the first active scale. -/
theorem comparison_active_viscosity_sq {gamma cstar : ℝ} (hg : 0 < gamma) (hc : 0 < cstar)
    (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (hm : ABKHomogenization.activeScale
      ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hc hg)⟩ ⟨gamma, hg⟩ ν ≤ m) :
    (ν : ℝ) ^ 2 ≤ cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ)) / 16 := by
  have hb := (ABKHomogenization.activeScale_le_iff _ _ _ _).mp hm
  change 4 * (ν : ℝ) ≤ Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ)) at hb
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ν.2.le) hb 2
  simp only [mul_pow, Real.sq_sqrt (div_nonneg hc.le hg.le)] at hsq
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
    show gamma * (m : ℝ) * (2 : ℕ) = 2 * gamma * (m : ℝ) by push_cast; ring,
    div_eq_mul_inv] at hsq
  linarith only [hsq]

/-- Floor and omission bounds for the number of upper shells. -/
theorem comparison_upper_block_card_bounds (c1 gamma : ℝ) (h0 : ℤ)
    (hh : 4 ≤ Blocks.blockWidth c1 gamma) (hh0 : 1 ≤ h0)
    (hcut : 4 * h0 ≤ Blocks.blockWidth c1 gamma) :
    (9 / 16 : ℝ) * c1 * (Real.sqrt gamma)⁻¹ ≤
      ((Blocks.blockWidth c1 gamma - h0 : ℤ) : ℝ) ∧
    ((Blocks.blockWidth c1 gamma - h0 : ℤ) : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ := by
  let h := Blocks.blockWidth c1 gamma
  let x := c1 * (Real.sqrt gamma)⁻¹
  have hfloor : h = ⌊x⌋ := rfl
  have hle : (h : ℝ) ≤ x := by rw [hfloor]; exact Int.floor_le x
  have hlt : x < (h : ℝ) + 1 := by rw [hfloor]; exact Int.lt_floor_add_one x
  have hh' : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0' : (1 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast hh0
  have hcut' : (4 : ℝ) * (h0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hcut
  push_cast
  change _ ≤ (h : ℝ) - h0 ∧ (h : ℝ) - h0 ≤ _
  constructor <;> linarith only [hle, hlt, hh', hh0', hcut']

/-- Diffusivity bounds obtained by squaring the ABK relative estimate. -/
theorem comparison_diffusivity_square_bounds {ν σ Z ε : ℝ}
    (hσ : 0 < σ) (hZ : 0 < Z) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hν : ν ^ 2 ≤ Z / 16)
    (hrel : |σ - Real.sqrt (ν ^ 2 + Z)| ≤ ε * σ) :
    (1 + ε)⁻¹ ^ 2 ≤ σ ^ 2 / Z ∧
      σ ^ 2 / Z ≤ (17 / 16) * (1 - ε)⁻¹ ^ 2 := by
  have ha : 0 < 1 + ε := by linarith only [hε₀]
  have hb : 0 < 1 - ε := sub_pos.mpr hε
  obtain ⟨hlo, hhi⟩ := abs_le.mp hrel
  have hl : (1 - ε) * σ ≤ Real.sqrt (ν ^ 2 + Z) := by linarith only [hhi]
  have hu : Real.sqrt (ν ^ 2 + Z) ≤ (1 + ε) * σ := by linarith only [hlo]
  have hls := pow_le_pow_left₀ (mul_nonneg hb.le hσ.le) hl 2
  have hus := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hls
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hus
  constructor
  · rw [inv_pow, le_div_iff₀ hZ, mul_comm ((1 + ε) ^ 2)⁻¹ Z, ← div_eq_mul_inv,
      div_le_iff₀ (sq_pos_of_pos ha), mul_comm (σ ^ 2)]
    linarith only [hus, sq_nonneg ν]
  · rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hZ (sq_pos_of_pos hb)]
    linarith only [hls, hν]

/-- Card bounds with the geometric weights of the upper shells. -/
theorem comparison_upper_shell_weight_bounds {gamma : ℝ} (hg : 0 < gamma) (m h h0 : ℤ)
    (hh0 : 0 ≤ h0) (hh : h0 ≤ h) :
    let a := (3 : ℝ) ^ (2 * gamma * (m : ℝ))
    let b := (3 : ℝ) ^ (2 * gamma * (h : ℝ))
    let N := ((h - h0 : ℤ) : ℝ)
    N * a ≤ (∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))) ∧
    (∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))) ≤ N * (a * b) := by
  dsimp only
  let S := Finset.Ioc (m + h0) (m + h)
  have hc : (S.card : ℤ) = h - h0 := by
    rw [Int.card_Ioc_of_le (m + h0) (m + h) (by omega)]
    ring
  have hc' : (S.card : ℝ) = ((h - h0 : ℤ) : ℝ) := by exact_mod_cast hc
  rw [← hc', ← nsmul_eq_mul, ← Finset.sum_const, ← nsmul_eq_mul, ← Finset.sum_const]
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    have hmk : (m : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show m ≤ k by have := (Finset.mem_Ioc.mp hk).1; omega)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hmk (by positivity))
  · apply Finset.sum_le_sum
    intro k hk
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← mul_add]
    have hkm : (k : ℝ) ≤ (m : ℝ) + h := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hkm (by positivity))

end SpontaneousStochasticity.Gain
