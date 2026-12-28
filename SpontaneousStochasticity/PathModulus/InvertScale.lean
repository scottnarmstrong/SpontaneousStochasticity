module

public import SpontaneousStochasticity.PathModulus.ScaleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Inverting the time steps to obtain the logarithmic modulus -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Interfaces.Gridselect
open scoped Topology

/-- At each positive distance below the initial step there is a bracketing pair of grids. -/
theorem modulusGridTime_bracket {gamma c : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hc₁ : c ≤ 1) (k : {m : ℤ // m ≠ 0} → ℕ) (N : ℕ)
    {delta : ℝ} (hδ : 0 < delta)
    (hN : delta ≤ modulusGridTime gamma c (modulusNegativeScale N).1 (k (modulusNegativeScale N))) :
    ∃ n ≥ N,
      modulusGridTime gamma c (modulusNegativeScale (n + 1)).1 (k (modulusNegativeScale (n + 1))) <
        delta ∧ delta ≤ modulusGridTime gamma c (modulusNegativeScale n).1 (k (modulusNegativeScale n)) := by
  let h (n : ℕ) := modulusGridTime gamma c (modulusNegativeScale n).1 (k (modulusNegativeScale n))
  have hs : ∃ n, h (N + n) < delta := by
    have hu (n : ℕ) : h (N + n) ≤ ((1 : ℝ) / 3) ^ (N + n + 1) := by
      refine (modulusGridTime_le_scale hg hc₁ (m := (modulusNegativeScale (N + n)).1)
        (by dsimp [modulusNegativeScale]; omega) _).trans_eq ?_
      change (3 : ℝ) ^ (-(((N + n : ℕ) : ℤ) + 1)) = _
      rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, one_div, inv_pow]
    have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 3) ^ (N + n + 1)) atTop (𝓝 0) := by
      have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 3)
        (by norm_num : (1 : ℝ) / 3 < 1)
      refine hh.comp (tendsto_atTop_mono (fun n => show n ≤ N + n + 1 by omega) tendsto_id)
    exact ((hlim.eventually (eventually_lt_nhds hδ)).mono fun n hn => (hu n).trans_lt hn).exists
  have hh := Nat.find_spec hs
  have hp : Nat.find hs ≠ 0 := by
    intro heq
    rw [heq, Nat.add_zero] at hh
    exact (not_lt_of_ge hN) hh
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp
  refine ⟨N + i, by omega, ?_, ?_⟩
  · rw [hi, Nat.add_succ] at hh
    exact hh
  · exact le_of_not_gt (Nat.find_min hs (by omega : i < Nat.find hs))

private theorem modulus_scale_pow_eq {gamma c : ℝ} (hc : 0 < c) (m : ℤ) (k : ℕ) :
    (3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) = (4 / c) * (3 : ℝ) ^ (2 - gamma) *
      ((3 : ℝ) ^ k) ^ (1 - gamma) * modulusGridTime gamma c m k := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hmain : (3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) =
      (3 : ℝ) ^ (2 - gamma) * (3 : ℝ) ^ ((2 - gamma) * ((m : ℝ) - 1)) := by
    rw [← Real.rpow_add h3]
    congr 1
    ring
  have hsplit : ((3 : ℝ) ^ k) ^ (1 - gamma) * (3 : ℝ) ^ (-(1 - gamma) * (k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
    rw [show (k : ℝ) * (1 - gamma) + -(1 - gamma) * k = 0 by ring, Real.rpow_zero]
  have hcancel : (4 / c) * (c / 4) = 1 := by field_simp
  rw [hmain, modulusGridTime_eq]
  calc
    _ = ((4 / c) * (c / 4)) * (3 : ℝ) ^ (2 - gamma) *
        (3 : ℝ) ^ ((2 - gamma) * ((m : ℝ) - 1)) *
        (((3 : ℝ) ^ k) ^ (1 - gamma) * (3 : ℝ) ^ (-(1 - gamma) * (k : ℝ))) := by
      rw [hcancel, hsplit, one_mul, mul_one]
    _ = _ := by ring

/-- In a bracket for `delta`, the spatial scale is bounded by the power-logarithmic modulus. -/
theorem modulus_scale_le_logarithmic {d : ℕ} {gamma c C : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 < C)
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (hgap : ∀ m, (3 : ℝ) ^ (k m) ≤ C * m.1.natAbs) (n : ℕ)
    {delta : ℝ} (hδ : 0 < delta)
    (h₁ : modulusGridTime gamma c (modulusNegativeScale (n + 1)).1 (k (modulusNegativeScale (n + 1))) <
      delta)
    (h₂ : delta ≤ modulusGridTime gamma c (modulusNegativeScale n).1 (k (modulusNegativeScale n))) :
    (3 : ℝ) ^ (modulusNegativeScale n).1 ≤
      (27 * (4 / c) * (3 : ℝ) ^ (2 - gamma) * (C / Real.log 3) ^ (1 - gamma)) ^
        (1 / (2 - gamma)) * delta ^ (1 / (2 - gamma)) *
        (Real.log (2 / delta)) ^ ((1 - gamma) / (2 - gamma)) := by
  let m := modulusNegativeScale n
  let h := modulusGridTime gamma c m.1 (k m)
  let a := 2 - gamma
  let b := 1 - gamma
  have ha : 0 < a := by dsimp [a]; linarith only [hg.2]
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hg.2]
  have hm : m.1 ≤ 0 := by dsimp [m, modulusNegativeScale]; omega
  have hmabs : (m.1.natAbs : ℝ) = -(m.1 : ℝ) := by
    have hv := congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos hm)
    simpa only [Int.cast_natCast, Int.cast_neg] using hv
  have h27 : h ≤ 27 * delta := ((modulusGridTime_step hg hc k hk n).2).trans
    (mul_le_mul_of_nonneg_left h₁.le (by norm_num))
  have hbnd : delta ≤ (3 : ℝ) ^ m.1 := h₂.trans (modulusGridTime_le_scale hg hc₁ hm _)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : (m.1.natAbs : ℝ) ≤ Real.log (2 / delta) / Real.log 3 := by
    have hs := Real.strictMonoOn_log.monotoneOn (show delta ∈ Set.Ioi 0 from hδ) (show (3 : ℝ) ^ m.1 ∈ Set.Ioi 0 from zpow_pos (by norm_num) _) hbnd
    rw [Real.log_zpow] at hs
    rw [le_div_iff₀ hlog3, hmabs, Real.log_div (by norm_num) hδ.ne']
    linarith only [hs, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hlogδ : 0 ≤ Real.log (2 / delta) := by
    have h' := (mul_nonneg (Nat.cast_nonneg (α := ℝ) m.1.natAbs) hlog3.le).trans
      ((le_div_iff₀ hlog3).mp hlog)
    exact h'
  have hkg : (3 : ℝ) ^ k m ≤ C / Real.log 3 * Real.log (2 / delta) := by
    refine (hgap m).trans ((mul_le_mul_of_nonneg_left hlog hC.le).trans_eq ?_)
    ring
  let D := 27 * (4 / c) * (3 : ℝ) ^ a * (C / Real.log 3) ^ b
  have hpower : ((3 : ℝ) ^ m.1) ^ a ≤ D * delta * (Real.log (2 / delta)) ^ b := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (m.1 : ℝ),
      modulus_scale_pow_eq hc]
    calc
      _ ≤ (4 / c) * (3 : ℝ) ^ a * ((C / Real.log 3) * Real.log (2 / delta)) ^ b * (27 * delta) := by
        gcongr
        exact (modulusGridTime_pos hc m.1 (k m) : 0 < h).le
      _ = _ := by rw [Real.mul_rpow (by positivity) hlogδ]; dsimp [D]; ring
  have hroot := Real.rpow_le_rpow (by positivity) hpower (one_div_nonneg.mpr ha.le)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ha.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogδ _),
    Real.mul_rpow (by positivity) hδ.le, ← Real.rpow_mul hlogδ, mul_one_div] at hroot
  exact hroot

end SpontaneousStochasticity.PathModulus
