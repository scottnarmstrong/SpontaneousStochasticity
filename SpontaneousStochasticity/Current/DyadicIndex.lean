module

public import SpontaneousStochasticity.Cellprob.CellEvent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The cell interval index and log losses at vanishing viscosity -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Filter
open scoped Topology

/-- The dyadic interval selected by the viscosity. -/
@[expose] noncomputable def current_dyadic_index (nu : ℝ) : ℕ :=
  ⌊Real.logb 2 nu⁻¹⌋₊

/-- For viscosities at most one the selected interval contains the viscosity. -/
theorem current_dyadic_index_bounds {nu : ℝ} (hnu : 0 < nu) (hnu1 : nu ≤ 1) :
    let i := current_dyadic_index nu
    (cellDyadicViscosity i).1 / 2 ≤ nu ∧ nu ≤ (cellDyadicViscosity i).1 ∧
      (i : ℝ) ≤ Real.logb 2 nu⁻¹ := by
  intro i
  have hp : (1 : ℝ) < 2 := by norm_num
  have hi : 0 < nu⁻¹ := inv_pos.mpr hnu
  have hl : 0 ≤ Real.logb 2 nu⁻¹ :=
    Real.logb_nonneg hp (one_le_inv₀ hnu |>.mpr hnu1)
  have hlo : (i : ℝ) ≤ Real.logb 2 nu⁻¹ := Nat.floor_le hl
  have hhi : Real.logb 2 nu⁻¹ < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx := (Real.le_logb_iff_rpow_le hp hi).mp hlo
  have hy := (Real.logb_lt_iff_lt_rpow hp hi).mp hhi
  rw [Real.rpow_natCast] at hx
  rw [← Nat.cast_succ, Real.rpow_natCast, pow_succ] at hy
  have ha : nu ≤ ((2 : ℝ) ^ i)⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ hi (by positivity : 0 < (2 : ℝ) ^ i)).mpr hx
  have hb : ((2 : ℝ) ^ i)⁻¹ / 2 ≤ nu := by
    have := (inv_le_inv₀ (by positivity : 0 < (2 : ℝ) ^ i * 2) hi).mpr hy.le
    simpa only [inv_inv, mul_inv_rev, div_eq_mul_inv, mul_comm ((2 : ℝ)⁻¹)] using this
  exact ⟨hb, ha, hlo⟩

/-- A positive viscosity power dominates the squared interval-index loss. -/
theorem current_dyadic_loss_tendsto_zero
    (nu : ℕ → {r : ℝ // 0 < r}) (hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0))
    {delta : ℝ} (hd : 0 < delta) :
    Tendsto (fun n => (1 + (current_dyadic_index (nu n).1 : ℝ)) ^ 2 * (nu n).1 ^ delta)
      atTop (𝓝 0) := by
  have hf : Tendsto (fun n => (nu n).1) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnu, Eventually.of_forall fun n => (nu n).2⟩
  have hd' : 0 < delta / 2 := by positivity
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero hd').comp hf
  have hsmall : Tendsto (fun n => (nu n).1 ^ (delta / 2)) atTop (𝓝 0) :=
    hnu.rpow_const_nhds_zero hd'
  have hlim : Tendsto (fun n => (1 + Real.logb 2 (nu n).1⁻¹) * (nu n).1 ^ (delta / 2))
      atTop (𝓝 0) := by
    have h := hsmall.sub (hlog.mul_const (Real.log 2)⁻¹)
    rw [zero_mul, sub_zero] at h
    refine h.congr fun n => ?_
    rw [Real.logb, Real.log_inv, neg_div, div_eq_mul_inv]
    simp only [Function.comp_def]
    ring
  have hlim' := hlim.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (nu n).2.le _)) ?_
  filter_upwards [hnu.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hi := (current_dyadic_index_bounds (nu n).2 hn.le).2.2
  have hle : (1 + (current_dyadic_index (nu n).1 : ℝ)) * (nu n).1 ^ (delta / 2) ≤
      (1 + Real.logb 2 (nu n).1⁻¹) * (nu n).1 ^ (delta / 2) :=
    mul_le_mul_of_nonneg_right (add_le_add_right hi 1) (Real.rpow_nonneg (nu n).2.le _)
  have hh : 0 ≤ (1 + (current_dyadic_index (nu n).1 : ℝ)) * (nu n).1 ^ (delta / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (nu n).2.le _)
  have hs := (sq_le_sq₀ hh (hh.trans hle)).mpr hle
  rw [mul_pow, ← Real.rpow_mul_natCast (nu n).2.le] at hs
  have htwo : delta / 2 * ((2 : ℕ) : ℝ) = delta := by norm_num
  simpa only [htwo] using hs

end SpontaneousStochasticity.Current
