module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import SpontaneousStochasticity.Gauss.Asymptotics
import Mathlib.Data.Int.Log
import Mathlib.Tactic.Linarith

/-! Bounds on the remaining time fractions. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

/-- The remaining fraction after halving the time interval repeatedly. -/
@[expose] noncomputable def fraction (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

theorem fraction_pos (i : ℕ) : 0 < fraction i := by
  unfold fraction
  positivity

theorem fraction_succ (i : ℕ) : fraction (i + 1) = fraction i * (1 / 2) :=
  pow_succ _ _

/-- Square roots of successive time fractions have a geometric majorant. -/
theorem sqrt_fraction_succ (i : ℕ) :
    Real.sqrt (fraction (i + 1)) ≤ (3 / 4 : ℝ) ^ i := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [fraction_succ, ← pow_mul, mul_comm i, pow_mul]
  have h : fraction i ≤ ((3 / 4 : ℝ) ^ 2) ^ i :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) i
  linarith [fraction_pos i]

/-- The first crossing loses at most a factor of two and takes logarithmically many steps. -/
theorem crossing {γ : ℝ} (hp : 0 < γ) (hl : γ < 1) :
    ∃ j : ℕ, γ / 2 < fraction j ∧ fraction j ≤ γ ∧
      (j : ℝ) * Real.log 2 ≤ Real.log 2 + |Real.log γ| := by
  have hex : ∃ i, fraction i ≤ γ := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hp (show (1/2 : ℝ) < 1 by norm_num)
    exact ⟨i, hi.le⟩
  have hs := Nat.find_spec hex
  have hm := fun {i : ℕ} (hi : i < Nat.find hex) => Nat.find_min hex hi
  cases hj : Nat.find hex with
  | zero =>
    rw [hj] at hs
    exact False.elim (hl.not_ge (by simpa [fraction] using hs))
  | succ n =>
    have hn : γ < fraction n := lt_of_not_ge (hm (show n < Nat.find hex by omega))
    rw [hj] at hs
    refine ⟨n+1, ?_, hs, ?_⟩
    · rw [fraction_succ]
      linarith
    have h := Real.log_le_log hp hn.le
    rw [fraction, Real.log_pow, one_div, Real.log_inv] at h
    push_cast
    linarith [neg_le_abs (Real.log γ)]

open Gauss

/-- All the radii up to the stopping index lie between γ and one in
spreading units. -/
theorem stop {γ : ℝ} (hg : 0 < γ) (h : γ ≤ 1 / 32) :
    ∃ J : ℕ, fraction J ≤ γ ∧ (J : ℝ) ≤ 2 * gaussianLogScale γ ∧
      ∀ i ≤ J, Real.sqrt (fraction i) ∈ Set.Icc γ 1 := by
  obtain ⟨J, hlo, hhi, hj⟩ := crossing hg (by linarith)
  refine ⟨J, hhi, ?_, ?_⟩
  · have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    unfold gaussianLogScale
    nlinarith only [hl, hu, hj, Nat.cast_nonneg (α := ℝ) J]
  intro i hi
  have hm : fraction J ≤ fraction i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩⟩
  rw [one_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A positive length can be rounded up to a triadic side. -/
theorem side {a : ℝ} (ha : 0 < a) :
    ∃ n : ℤ, a ≤ (3 : ℝ) ^ n ∧ (3 : ℝ) ^ n ≤ 3 * a := by
  have hb : 1 < (3 : ℕ) := by decide
  refine ⟨Int.clog 3 a, Int.self_le_zpow_clog hb a, ?_⟩
  have hl : (3 : ℝ) ^ (Int.clog 3 a - 1) < a := Int.zpow_pred_clog_lt_self hb ha
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at hl
  linarith

end SpontaneousStochasticity.Sharp.Dyadic
