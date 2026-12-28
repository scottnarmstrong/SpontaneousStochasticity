module

public import SpontaneousStochasticity.Interfaces.Gauss
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice
public import Mathlib.Data.Int.Log

/-! # Parameters for the fixed-time Gaussian comparison -/

public section

namespace SpontaneousStochasticity.Gauss

open Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open scoped NNReal

/-- Number of exponential clocks. -/
@[expose] noncomputable def gaussianClockCount (gamma : ℝ) : ℕ :=
  ⌊Real.rpow gamma (-(1 : ℝ) / 12)⌋₊

/-- Rate of each exponential clock. -/
@[expose] noncomputable def gaussianClockRate (gamma : ℝ) (t : ℝ≥0) : ℝ :=
  (gaussianClockCount gamma : ℝ) / (t : ℝ)

/-- Relative time window. -/
@[expose] noncomputable def gaussianWindow (gamma : ℝ) : ℝ :=
  Real.rpow (gaussianClockCount gamma : ℝ) (-(2 : ℝ) / 5)

/-- The large cube has side length `3 ^ (m + gaussianCubeEnlargement gamma)`. -/
@[expose] noncomputable def gaussianCubeEnlargement (gamma : ℝ) : ℤ :=
  Int.clog 3 (Real.rpow gamma (-(1 : ℝ) / 24))

/-- Index of the small comparison cubes. -/
@[expose] noncomputable def gaussianWindowScale (gamma : ℝ) (m : ℤ) : ℤ :=
  m + Int.clog 3 (Real.rpow (gaussianWindow gamma) ((2 / 3) / (2 - gamma)))

/-- The centers used for the fixed-time window. -/
@[expose] noncomputable def gaussianWindowGrid (d : ℕ) (gamma : ℝ) (m : ℤ) : Set (Vec d) :=
  triadicLattice ((3 : ℝ) ^ (gaussianWindowScale gamma m - 2)) ∩
    openCube 0 ((3 : ℝ) ^ (m + gaussianCubeEnlargement gamma + 1))

theorem gaussianClockCount_pos {gamma : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1) :
    0 < gaussianClockCount gamma := by
  refine Nat.floor_pos.2 ?_
  rw [← Real.rpow_zero gamma]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem gaussianClockRate_pos {gamma : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    {t : ℝ≥0} (ht : 0 < t) : 0 < gaussianClockRate gamma t :=
  div_pos (by exact_mod_cast gaussianClockCount_pos hg hg1) (by exact_mod_cast ht)

theorem gaussianWindow_pos_le_one {gamma : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1) :
    0 < gaussianWindow gamma ∧ gaussianWindow gamma ≤ 1 := by
  have hk : 1 ≤ (gaussianClockCount gamma : ℝ) := by
    exact_mod_cast gaussianClockCount_pos hg hg1
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hk) _, ?_⟩
  rw [← Real.rpow_zero (gaussianClockCount gamma : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

theorem gaussianCubeEnlargement_le_iff {gamma : ℝ} (hg : 0 < gamma) (K : ℤ) :
    gaussianCubeEnlargement gamma ≤ K ↔ Real.rpow gamma (-(1 : ℝ) / 24) ≤ (3 : ℝ) ^ K :=
  (Int.le_zpow_iff_clog_le (by decide : 1 < (3 : ℕ)) (Real.rpow_pos_of_pos hg _)).symm

theorem gaussianCubeEnlargement_bounds {gamma : ℝ} (hg : 0 < gamma) :
    let K := gaussianCubeEnlargement gamma
    Real.rpow gamma (-(1 : ℝ) / 24) ≤ (3 : ℝ) ^ K ∧
      (3 : ℝ) ^ K < 3 * Real.rpow gamma (-(1 : ℝ) / 24) := by
  intro K
  refine ⟨(gaussianCubeEnlargement_le_iff hg K).1 le_rfl, ?_⟩
  have h := Int.zpow_pred_clog_lt_self (by decide : 1 < (3 : ℕ))
    (Real.rpow_pos_of_pos hg (-(1 : ℝ) / 24))
  change (3 : ℝ) ^ (K - 1) < _ at h
  rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
  change (3 : ℝ) ^ K < 3 * gamma ^ (-(1 : ℝ) / 24)
  norm_num at h
  linarith only [h]

private theorem gaussian_window_power {eta gamma : ℝ} (he : 0 ≤ eta) (hg : gamma < 2) :
    (eta ^ ((2 / 3) / (2 - gamma))) ^ (2 - gamma) = eta ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul he, div_mul_cancel₀ _ (sub_pos.mpr hg).ne']

theorem gaussianWindowScale_le_iff {gamma : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (m n : ℤ) :
    gaussianWindowScale gamma m ≤ n ↔ Real.rpow (gaussianWindow gamma) (2 / 3) ≤
      Real.rpow 3 ((2 - gamma) * ((n - m : ℤ) : ℝ)) := by
  have hgamma2 : gamma < 2 := hg1.trans_lt (by norm_num)
  have he := (gaussianWindow_pos_le_one hg hg1).1
  change m + Int.clog 3 ((gaussianWindow gamma) ^ ((2 / 3) / (2 - gamma))) ≤ n ↔
    (gaussianWindow gamma) ^ (2 / 3 : ℝ) ≤ (3 : ℝ) ^ ((2 - gamma) * ((n - m : ℤ) : ℝ))
  rw [← le_sub_iff_add_le', ← Int.le_zpow_iff_clog_le (by decide : 1 < (3 : ℕ))
    (Real.rpow_pos_of_pos he _)]
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg he.le _) (zpow_nonneg (by norm_num) _)
    (sub_pos.mpr hgamma2), gaussian_window_power he.le hgamma2, ← Real.rpow_intCast_mul (by norm_num), mul_comm]
  norm_num

/-- The window cubes have side length at most `3 * eta^(1/3)` times the
side length at the observation index. -/
theorem gaussianWindowScale_width {gamma : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1) (m : ℤ) :
    (3 : ℝ) ^ (gaussianWindowScale gamma m - m) ≤
      3 * Real.rpow (gaussianWindow gamma) (1 / 3) := by
  obtain ⟨he, he1⟩ := gaussianWindow_pos_le_one hg hg1
  let eta := gaussianWindow gamma
  let q := Int.clog 3 (eta ^ ((2 / 3) / (2 - gamma)))
  have hq : (3 : ℝ) ^ (q - 1) < eta ^ ((2 / 3) / (2 - gamma)) :=
    Int.zpow_pred_clog_lt_self (by decide : 1 < (3 : ℕ)) (Real.rpow_pos_of_pos he _)
  have he' : eta ^ ((2 / 3) / (2 - gamma)) ≤ eta ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 <|
      (le_div_iff₀ (by linarith only [hg1])).2 (by linarith only [hg])
  have h := hq.trans_le he'
  rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
  norm_num at h
  change (3 : ℝ) ^ (m + q - m) ≤ 3 * eta ^ (1 / 3 : ℝ)
  rw [show m + q - m = q by omega]
  linarith only [h]

/-- Comparison of `Dt` with the crossing-time scale at index `m`. -/
theorem gaussian_spreading_time_bounds {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m) :
    let D := Real.sqrt (cstar / gamma)
    D * (t : ℝ) / 9 < Real.rpow 3 ((2 - gamma) * (m : ℝ)) ∧
      Real.rpow 3 ((2 - gamma) * (m : ℝ)) ≤ D * (t : ℝ) := by
  intro D
  have hgamma2 : 0 < 2 - gamma := by linarith only [hg.2]
  let R := inviscidSpreadingLength hg hcstar t
  have hbase : 0 ≤ D * (t : ℝ) := by positivity
  have hR : 0 ≤ R := Real.rpow_nonneg hbase _
  have hpow : Real.rpow R (2 - gamma) = D * (t : ℝ) := by
    change ((D * (t : ℝ)) ^ (1 / (2 - gamma))) ^ (2 - gamma) = _
    rw [← Real.rpow_mul hbase, div_mul_cancel₀ _ hgamma2.ne', Real.rpow_one]
  have hlow : ((3 : ℝ) ^ m) ^ (2 - gamma) ≤ R ^ (2 - gamma) :=
    Real.rpow_le_rpow (zpow_nonneg (by norm_num) m) hm.1 hgamma2.le
  have hupp := (Real.rpow_lt_rpow_iff hR (zpow_nonneg (by norm_num) (m + 1)) hgamma2).2 hm.2
  have hpow' : R ^ (2 - gamma) = D * (t : ℝ) := hpow
  rw [← Real.rpow_intCast_mul (by norm_num), mul_comm (m : ℝ), hpow'] at hlow
  rw [hpow', zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0),
    Real.mul_rpow (zpow_nonneg (by norm_num) m) (by norm_num), ← Real.rpow_intCast_mul (by norm_num),
    mul_comm (m : ℝ)] at hupp
  have h9 : Real.rpow 3 (2 - gamma) ≤ 9 := by
    calc
      _ ≤ Real.rpow 3 (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hg.1])
      _ = 9 := by norm_num
  have hh := hupp.trans_le (mul_le_mul_of_nonneg_left h9 (Real.rpow_nonneg (by norm_num) _))
  exact ⟨(div_lt_iff₀ (by norm_num)).2 hh, hlow⟩

end SpontaneousStochasticity.Gauss
