module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # The polynomial majorant for the block defect -/

public section

namespace SpontaneousStochasticity.Composite

/-- The block majorant on a tile at the base scale, with scaled derivative
size H, ellipticity factors L⁺ and L⁻, and perturbation size K. -/
@[expose] noncomputable def blockDefectMajorant (H Lminus Lplus K : ℝ) : ℝ :=
  (1 + H) ^ (1 / 255 : ℝ) * (1 + Lminus) ^ (1 / 255 : ℝ) *
    (Lplus + Lminus + Lminus * K ^ 2) + 1 + H ^ 2

/-- The loss in lower ellipticity is absorbed by the geometric gain in
the scaled derivative size of a smaller cube. -/
theorem block_descendant_product_le {j : ℕ} {HU HW LU LW : ℝ}
    (hLU₀ : 0 ≤ LU) (hHW₀ : 0 ≤ HW) (hLW₀ : 0 ≤ LW)
    (hH : HU ≤ (3 : ℝ) ^ (-(j : ℝ)) * HW) (hL : LU ≤ (3 : ℝ) ^ ((j : ℝ) / 256) * LW) :
    HU * LU ≤ HW * LW := by
  calc
    HU * LU ≤ ((3 : ℝ) ^ (-(j : ℝ)) * HW) * ((3 : ℝ) ^ ((j : ℝ) / 256) * LW) :=
      mul_le_mul hH hL hLU₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hHW₀)
    _ = ((3 : ℝ) ^ (-(j : ℝ)) * 3 ^ ((j : ℝ) / 256)) * (HW * LW) := by ring
    _ ≤ 1 * (HW * LW) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          linarith only [show (0 : ℝ) ≤ j from Nat.cast_nonneg j])) (mul_nonneg hHW₀ hLW₀)
    _ = _ := one_mul _

/-- The deterministic arithmetic in the majorant estimate. The input
bounds compare the two cube sizes in the four-term sensitivity estimate. -/
theorem block_sensitivity_le_majorant {C HU LU HW Lminus Lplus K E : ℝ} (j : ℕ)
    (hC : 0 ≤ C) (hHU : 0 ≤ HU) (hLU : 0 ≤ LU) (hHW : 0 ≤ HW)
    (hLminus : 0 ≤ Lminus) (hLplus : 0 ≤ Lplus)
    (hH : HU ≤ (3 : ℝ) ^ (-(j : ℝ)) * HW)
    (hL : LU ≤ (3 : ℝ) ^ ((j : ℝ) / 256) * Lminus)
    (hE : E ^ 2 ≤ 2 * (3 : ℝ) ^ ((j : ℝ) / 256) * (Lplus + Lminus)) :
    C * (1 + HU * LU) ^ (1 / 255 : ℝ) * E ^ 2 +
      C * (1 + HU * LU) ^ (1 / 255 : ℝ) * (LU * K ^ 2) +
      C * HU ^ 2 + C * min 1 (HU * LU) ^ 2 ≤
        (2 * C) * (3 : ℝ) ^ ((j : ℝ) / 128) * blockDefectMajorant HW Lminus Lplus K := by
  let r := (3 : ℝ) ^ ((j : ℝ) / 256)
  let A := (1 + HU * LU) ^ (1 / 255 : ℝ)
  let B := (1 + HW) ^ (1 / 255 : ℝ) * (1 + Lminus) ^ (1 / 255 : ℝ)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) (by positivity)
  have hA₀ : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hAB : A ≤ B := by
    have hprod := block_descendant_product_le hLU hHW hLminus hH hL
    dsimp only [A, B]
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + HW) (by positivity : 0 ≤ 1 + Lminus)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hHW, hLminus, hprod, show (1 + HW) * (1 + Lminus) =
      1 + HW * Lminus + HW + Lminus by ring]
  have hHu : HU ≤ HW := hH.trans (mul_le_of_le_one_left hHW
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hj)))
  have ht₁ : C * A * E ^ 2 ≤ 2 * C * r * B * (Lplus + Lminus) := by
    calc
      _ ≤ C * B * (2 * r * (Lplus + Lminus)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAB hC) hE (sq_nonneg _) (mul_nonneg hC hB₀)
      _ = _ := by ring
  have ht₂ : C * A * (LU * K ^ 2) ≤ 2 * C * r * B * (Lminus * K ^ 2) := by
    calc
      _ ≤ C * B * ((r * Lminus) * K ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAB hC)
          (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
          (mul_nonneg hLU (sq_nonneg _)) (mul_nonneg hC hB₀)
      _ = C * r * B * (Lminus * K ^ 2) := by ring
      _ ≤ _ := by
        have hbase : 0 ≤ C * r * B * (Lminus * K ^ 2) := by positivity
        linarith only [hbase, show 2 * C * r * B * (Lminus * K ^ 2) =
          2 * (C * r * B * (Lminus * K ^ 2)) by ring]
  have hCr : C ≤ 2 * C * r := by
    have h₂ : C ≤ 2 * C := by linarith only [hC]
    exact h₂.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hC) hr)
  have ht₃ : C * HU ^ 2 ≤ 2 * C * r * HW ^ 2 :=
    mul_le_mul hCr (pow_le_pow_left₀ hHU hHu 2) (sq_nonneg _) (by positivity)
  have ht₄ : C * min 1 (HU * LU) ^ 2 ≤ 2 * C * r := by
    have hm : 0 ≤ min 1 (HU * LU) := le_min zero_le_one (mul_nonneg hHU hLU)
    have hq : min 1 (HU * LU) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hm (min_le_left _ _) 2
    exact (mul_le_of_le_one_right hC hq).trans hCr
  have hM : 0 ≤ blockDefectMajorant HW Lminus Lplus K := by
    change 0 ≤ B * (Lplus + Lminus + Lminus * K ^ 2) + 1 + HW ^ 2
    positivity
  have hr' : r ≤ (3 : ℝ) ^ ((j : ℝ) / 128) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hj])
  change C * A * _ + C * A * _ + _ + _ ≤ _
  calc
    _ ≤ 2 * C * r * blockDefectMajorant HW Lminus Lplus K := by
      change _ ≤ 2 * C * r * (B * (Lplus + Lminus + Lminus * K ^ 2) + 1 + HW ^ 2)
      linarith only [add_le_add (add_le_add (add_le_add ht₁ ht₂) ht₃) ht₄,
        show 2 * C * r * (B * (Lplus + Lminus + Lminus * K ^ 2) + 1 + HW ^ 2) =
          2 * C * r * B * (Lplus + Lminus) + 2 * C * r * B * (Lminus * K ^ 2) +
          2 * C * r * HW ^ 2 + 2 * C * r by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr'
      (mul_nonneg (by norm_num) hC)) hM

end SpontaneousStochasticity.Composite
