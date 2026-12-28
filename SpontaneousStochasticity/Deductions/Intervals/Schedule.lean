module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
public import SpontaneousStochasticity.Sharp.Dyadic.Scales
public import SpontaneousStochasticity.Sharp.Dyadic.Grid
public import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Log

/-! # The dyadic times and the nearest triadic mesh centers -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization Set Gauss Sharp.Dyadic PathResults
open scoped NNReal

noncomputable section

/-- The selected time and its diffusion length. -/
@[expose] def remaining (t : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  (fraction i * (t : ℝ)).toNNReal

theorem remaining_coe (t : ℝ≥0) (i : ℕ) :
    (remaining t i : ℝ) = fraction i * (t : ℝ) :=
  Real.coe_toNNReal _ (mul_nonneg (fraction_pos i).le t.2)

theorem remaining_pos {t : ℝ≥0} (ht : 0 < t) (i : ℕ) :
    0 < remaining t i := by
  change 0 < (remaining t i : ℝ)
  rw [remaining_coe]
  exact mul_pos (fraction_pos i) ht

/-- At the first crossing all the selected times meet the lower bound of
Lemma 9.3, even the final unsmoothed interval. -/
theorem schedule {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) :
    ∃ J : ℕ, fraction J ≤ γ ∧ (J : ℝ) ≤ 2 * gaussianLogScale γ ∧
      ∀ i ≤ J, γ/2 < fraction i ∧ γ ≤ Real.sqrt (fraction i) ∧ fraction i ≤ 1 := by
  obtain ⟨J, hlo, hhi, hj⟩ := crossing hg.1 (by linarith [hg.2])
  refine ⟨J,hhi,?_,?_⟩
  · have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    unfold gaussianLogScale
    nlinarith only [hl, hu, hj, Nat.cast_nonneg (α := ℝ) J]
  intro i hi
  have hm : fraction J ≤ fraction i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  refine ⟨hlo.trans_le hm, Real.le_sqrt_of_sq_le ?_, pow_le_one₀ (by norm_num) (by norm_num)⟩
  nlinarith only [hg.1, hg.2, hlo, hm]

/-- Each side is rounded upward in units of the inner ninth of the cube. -/
@[expose] def scaleIndex (γ A R : ℝ) (i : ℕ) : ℤ :=
  Int.clog 3 (A * Real.sqrt (gaussianLogScale γ) * (R * Real.sqrt (fraction i))) + 2

theorem scale_bounds {γ A R : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (i : ℕ) :
    let b := A * Real.sqrt (gaussianLogScale γ) * (R * Real.sqrt (fraction i))
    let l := (3 : ℝ) ^ scaleIndex γ A R i
    9*b ≤ l ∧ l < 27*b := by
  intro b l
  have hb : 0 < b := mul_pos (mul_pos (zero_lt_one.trans_le hA)
    (Real.sqrt_pos.mpr (gaussianLogScale_pos γ))) (mul_pos hR (Real.sqrt_pos.mpr (fraction_pos i)))
  have hlo := Int.self_le_zpow_clog (R := ℝ) (by decide : 1 < (3:ℕ)) b
  have hhi := Int.zpow_pred_clog_lt_self (R := ℝ) (by decide : 1 < (3:ℕ)) hb
  norm_num at hlo hhi
  have he : l = 9*(3:ℝ)^Int.clog 3 b := by
    unfold l scaleIndex b
    rw [zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
    norm_num
    ring
  rw [he]
  rw [zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0), zpow_one] at hhi
  constructor <;> linarith only [hlo,hhi]

theorem scale_side {γ A R a : ℝ} {t : ℝ≥0} (hA : 1 ≤ A) (hR : 0 < R)
    (_ht : 0 < t) (he : a * (t : ℝ) = R^2) (i : ℕ) :
    diffusiveSide γ A a (remaining t i) (scaleIndex γ A R i) := by
  have hh : a * (remaining t i : ℝ) = (R * Real.sqrt (fraction i))^2 := by
    rw [remaining_coe, mul_left_comm, he, mul_pow, Real.sq_sqrt (fraction_pos i).le, mul_comm]
  rw [diffusiveSide, hh, Real.sqrt_sq (by positivity)]
  have he' : (3 : ℝ)^(scaleIndex γ A R i-2) = (3:ℝ)^scaleIndex γ A R i / 9 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [he']
  obtain ⟨hl,hu⟩ := scale_bounds (γ := γ) hA hR i
  constructor <;> linarith only [hl,hu]

theorem scale_ratio {γ A R : ℝ} (hγ : 0 < γ) (hA : 1 ≤ A) (hR : 0 < R)
    (i : ℕ) (hi : γ ≤ Real.sqrt (fraction i)) :
    γ * (3 : ℝ)^scaleIndex γ A R 0 ≤ 3 * (3 : ℝ)^scaleIndex γ A R i := by
  obtain ⟨_,hu⟩ := scale_bounds (γ := γ) hA hR 0
  obtain ⟨hl,_⟩ := scale_bounds (γ := γ) hA hR i
  simp only [fraction, pow_zero, Real.sqrt_one, mul_one] at hu
  have hx := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 27 * A * Real.sqrt (gaussianLogScale γ) * R by positivity)
  have hy := mul_le_mul_of_nonneg_left hu.le hγ.le
  linarith only [hx,hy,hl]

/-- The grid spacing is exactly the side of the twenty-seventh subcube. -/
@[expose] def meshIndex (γ : ℝ) := ⌈20 * γ⁻¹⌉₊

abbrev Grid (d : ℕ) (γ : ℝ) := ↥(LocalBlock.localBlock_parentGrid d (meshIndex γ))

@[expose] def gridCenter {d : ℕ} {γ : ℝ} (n : ℤ) (k : Grid d γ) : Vec d :=
  fun i => (3 : ℝ)^(n-3) * (k.val i : ℝ)

theorem grid_card (d : ℕ) {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) :
    (Fintype.card (Grid d γ) : ℝ) ≤ (50 * γ⁻¹)^d := by
  rw [Fintype.card_coe, LocalBlock.localBlock_card_parentGrid]
  push_cast
  have hn : (meshIndex γ : ℝ) < 20 * γ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi := (one_le_inv₀ hg).mpr hg'
  exact pow_le_pow_left₀ (by positivity) (by linarith) d

theorem grid_zero (d : ℕ) (γ : ℝ) : ∃ k : Grid d γ, ∀ n, gridCenter n k = 0 := by
  refine ⟨⟨0, Finset.mem_Icc.mpr ⟨fun _ => neg_nonpos.mpr (Int.natCast_nonneg _),
    fun _ => Int.natCast_nonneg _⟩⟩, ?_⟩
  intro n
  ext i
  simp [gridCenter]

/-- The nearest grid center covers every point in the full-time inner cube.
The same rectangular index bound is used for every remaining time. -/
theorem grid_cover {d : ℕ} {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1)
    {n m : ℤ} (hscale : γ * (3:ℝ)^m ≤ 3 * (3:ℝ)^n)
    (x : Vec d) (hx : x ∈ openCube 0 ((3:ℝ)^(m-1))) :
    ∃ k : Grid d γ, x ∈ openCube (gridCenter n k) ((3:ℝ)^(n-2)) := by
  let a := (3 : ℝ)^(n-3)
  have ha : 0 < a := by unfold a; positivity
  have hm : (3 : ℝ)^(m-1) = (3:ℝ)^m/3 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have hn : (3 : ℝ)^(n-2) = 3*a := by
    unfold a
    rw [show n-2 = (n-3)+1 by omega, zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have hn' : (3 : ℝ)^n = 27*a := by
    unfold a
    rw [zpow_sub₀ (by norm_num)]
    norm_num
    ring
  let k := fun i : Fin d => round (x i / a)
  have he (i : Fin d) : |x i - a * (k i : ℝ)| ≤ a/2 := by
    rw [show x i - a * (k i : ℝ) = a * (x i / a - (k i : ℝ)) by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne'], abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) ha.le).trans_eq (by ring)
  have hN : 20 * γ⁻¹ ≤ (meshIndex γ : ℝ) := Nat.le_ceil _
  have hx' (i : Fin d) : |x i| < (3:ℝ)^m/6 := by
    have h := hx i (mem_univ i)
    change 0 - (3:ℝ)^(m-1)/2 < x i ∧ x i < 0 + (3:ℝ)^(m-1)/2 at h
    rw [hm] at h
    exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hratio : (3:ℝ)^m/6 ≤ a*(14*γ⁻¹) := by
    rw [show a*(14*γ⁻¹) = a*14/γ by ring, le_div_iff₀ hg]
    rw [hn'] at hscale
    nlinarith only [hscale, ha]
  have hmem : k ∈ LocalBlock.localBlock_parentGrid d (meshIndex γ) := by
    apply Finset.mem_Icc.mpr
    constructor <;> intro i
    · have h₁ := (abs_lt.mp (hx' i)).1
      have h₂ := (abs_le.mp (he i)).2
      have h₃ := mul_le_mul_of_nonneg_left hN ha.le
      have h₄ := mul_le_mul_of_nonneg_left ((one_le_inv₀ hg).mpr hg') ha.le
      have h : a * (-(meshIndex γ : ℝ)) ≤ a * (k i : ℝ) := by
        nlinarith only [h₁,h₂,h₃,h₄,hratio,ha]
      exact_mod_cast le_of_mul_le_mul_left h ha
    · have h₁ := (abs_lt.mp (hx' i)).2
      have h₂ := (abs_le.mp (he i)).1
      have h₃ := mul_le_mul_of_nonneg_left hN ha.le
      have h₄ := mul_le_mul_of_nonneg_left ((one_le_inv₀ hg).mpr hg') ha.le
      have h : a * (k i : ℝ) ≤ a * meshIndex γ := by
        nlinarith only [h₁,h₂,h₃,h₄,hratio,ha]
      exact_mod_cast le_of_mul_le_mul_left h ha
  refine ⟨⟨k,hmem⟩, ?_⟩
  intro i _
  rw [hn]
  change a * (k i : ℝ) - 3*a/2 < x i ∧ x i < a * (k i : ℝ) + 3*a/2
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he i)
  constructor <;> linarith

end

end SpontaneousStochasticity.Deductions.Intervals
