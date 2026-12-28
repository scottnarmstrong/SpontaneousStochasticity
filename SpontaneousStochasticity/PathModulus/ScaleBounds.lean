module

public import SpontaneousStochasticity.PathModulus.TimeScale
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # Bounds for the time steps at decreasing spatial scales -/

public section

namespace SpontaneousStochasticity.PathModulus

open Interfaces.Gridselect
open scoped Topology

/-- Index the scales `-1, -2, …` by natural numbers. -/
@[expose] def modulusNegativeScale (n : ℕ) : {m : ℤ // m ≠ 0} :=
  ⟨-((n : ℤ) + 1), by omega⟩

theorem modulusNegativeScale_natAbs (n : ℕ) : (modulusNegativeScale n).1.natAbs = n + 1 := by
  change (-((n : ℤ) + 1)).natAbs = n + 1
  rw [← Int.natCast_succ, Int.natAbs_neg, Int.natAbs_natCast]

private theorem modulus_gap_mono_step {d : ℕ} {c : ℝ} (hc : 0 < c)
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m)) (n : ℕ) :
    k (modulusNegativeScale n) ≤ k (modulusNegativeScale (n + 1)) ∧
      k (modulusNegativeScale (n + 1)) ≤ k (modulusNegativeScale n) + 1 := by
  let m := modulusNegativeScale n
  let m' := modulusNegativeScale (n + 1)
  have harg : (m.1.natAbs : ℝ) ≤ m'.1.natAbs := by
    simp [m, m', modulusNegativeScale_natAbs]
  have harg3 : (m'.1.natAbs : ℝ) ≤ 3 * m.1.natAbs := by
    simp only [m, m', modulusNegativeScale_natAbs, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · apply (hk m).2
    exact ⟨(hk m').1.1, (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left harg (by positivity)) hc.le).trans (hk m').1.2⟩
  · apply (hk m').2
    refine ⟨Nat.le_succ_of_le (hk m).1.1, ?_⟩
    rw [pow_succ, mul_comm _ (3 : ℝ)]
    calc
      _ ≤ (8 * d * (3 * m.1.natAbs) : ℝ) / c :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left harg3 (by positivity)) hc.le
      _ = 3 * ((8 * d * m.1.natAbs : ℝ) / c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hk m).1.2 (by norm_num)

/-- A decrease of one spatial scale shortens the time step by a factor at most 27. -/
theorem modulusGridTime_step {d : ℕ} {gamma c : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < c)
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m)) (n : ℕ) :
    let m := modulusNegativeScale n
    let m' := modulusNegativeScale (n + 1)
    modulusGridTime gamma c m'.1 (k m') < modulusGridTime gamma c m.1 (k m) ∧
      modulusGridTime gamma c m.1 (k m) ≤ 27 * modulusGridTime gamma c m'.1 (k m') := by
  intro m m'
  have hm : (m.1 : ℝ) - (m'.1 : ℝ) = 1 := by
    dsimp [m, m', modulusNegativeScale]
    push_cast
    ring
  obtain ⟨hk₀, hk₁⟩ := modulus_gap_mono_step hc k hk n
  change k m ≤ k m' at hk₀
  change k m' ≤ k m + 1 at hk₁
  have hk₀' : (k m : ℝ) ≤ k m' := by exact_mod_cast hk₀
  have hk₁' : (k m' : ℝ) ≤ k m + 1 := by exact_mod_cast hk₁
  let E (v : {m : ℤ // m ≠ 0}) := (2 - gamma) * ((v.1 : ℝ) - 1) - (1 - gamma) * (k v : ℝ)
  have hdiff : E m - E m' = (2 - gamma) + (1 - gamma) * ((k m' : ℝ) - k m) := by
    dsimp [E]
    linear_combination (2 - gamma) * hm
  have hpos : 0 < E m - E m' := by
    rw [hdiff]
    exact add_pos_of_pos_of_nonneg (by linarith only [hg.2])
      (mul_nonneg (by linarith only [hg.2]) (sub_nonneg.mpr hk₀'))
  have hle : E m - E m' ≤ 3 := by
    rw [hdiff]
    have hb := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hk₁') (show 0 ≤ 1 - gamma by
      linarith only [hg.2])
    linarith only [hb, hg.1]
  have ht (v : {m : ℤ // m ≠ 0}) :
      modulusGridTime gamma c v.1 (k v) = (c / 4) * (3 : ℝ) ^ E v := by
    rw [modulusGridTime_eq, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 2
    dsimp [E]
    ring
  rw [ht, ht]
  constructor
  · exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_pos.mp hpos)) (by positivity)
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (sub_le_iff_le_add.mp hle)
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ (3 : ℝ) = 27 by
      norm_num] at h
    calc
      _ ≤ c / 4 * (3 : ℝ) ^ E m' * 27 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.trans_eq (mul_comm _ _)) (by positivity)
      _ = _ := by ring

/-- The window step is bounded above by `3 ^ m` on the negative scales. -/
theorem modulusGridTime_le_scale {gamma c : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc₁ : c ≤ 1)
    {m : ℤ} (hm : m ≤ 0) (k : ℕ) :
    modulusGridTime gamma c m k ≤ (3 : ℝ) ^ m := by
  have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
  have h₁ : (2 - gamma) * ((m : ℝ) - 1) ≤ m := by
    have hgamma : 0 ≤ 1 - gamma := by linarith only [hg.2]
    have hmul := mul_nonpos_of_nonneg_of_nonpos hgamma hm'
    linarith only [hmul, hg.2]
  have h₂ : (3 : ℝ) ^ (-(1 - gamma) * (k : ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg.2]) (Nat.cast_nonneg k))
  rw [modulusGridTime_eq, ← Real.rpow_intCast]
  calc
    _ ≤ 1 * (3 : ℝ) ^ (m : ℝ) * 1 := by
      gcongr
      · linarith only [hc₁]
      · norm_num
    _ = _ := by rw [one_mul, mul_one]

/-- The inverse step bound used to count windows. -/
theorem modulusGridTime_inv_le {gamma c : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < c)
    {m : ℤ} (hm : m ≤ 0) (k : ℕ) :
    (modulusGridTime gamma c m k)⁻¹ ≤
      (36 / c) * (3 : ℝ) ^ (2 * m.natAbs) * ((3 : ℝ) ^ k) ^ 2 := by
  have hm' : (m.natAbs : ℝ) = -(m : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos hm)
    simpa only [Int.cast_natCast, Int.cast_neg] using h
  have hA : -((2 - gamma) * ((m : ℝ) - 1)) ≤ 2 * (m.natAbs : ℝ) + 2 := by
    have hmul := mul_nonneg hg.1.le (show 0 ≤ (m.natAbs : ℝ) + 1 by positivity)
    rw [hm'] at hmul
    rw [hm']
    linarith only [hmul]
  have hB : -(-(1 - gamma) * (k : ℝ)) ≤ 2 * (k : ℝ) := by
    have hmul := mul_nonneg hg.1.le (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hmul, Nat.cast_nonneg (α := ℝ) k]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hC : (c / 4)⁻¹ = 4 / c := inv_div ..
  rw [modulusGridTime_eq, mul_inv, mul_inv, ← Real.rpow_neg h3.le, ← Real.rpow_neg h3.le, hC]
  have ha := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hA
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hB
  have ha' : (3 : ℝ) ^ (2 * (m.natAbs : ℝ) + 2) = (3 : ℝ) ^ (2 * m.natAbs) * 9 := by
    rw [Real.rpow_add h3, show (2 : ℝ) * (m.natAbs : ℝ) = ((2 * m.natAbs : ℕ) : ℝ) by
      push_cast; rfl, Real.rpow_natCast]
    norm_num
  have hb' : (3 : ℝ) ^ (2 * (k : ℝ)) = ((3 : ℝ) ^ k) ^ 2 := by
    rw [mul_comm, Real.rpow_mul h3.le, Real.rpow_natCast, Real.rpow_two]
  rw [ha'] at ha
  rw [hb'] at hb
  calc
    _ ≤ (4 / c) * ((3 : ℝ) ^ (2 * m.natAbs) * 9) * ((3 : ℝ) ^ k) ^ 2 := by gcongr
    _ = _ := by ring

end SpontaneousStochasticity.PathModulus
