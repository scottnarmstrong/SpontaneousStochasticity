module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Smallness thresholds for fixed-time spreading -/

public section

namespace SpontaneousStochasticity.SpreadingTheorem

open Filter Set
open scoped Topology

private theorem spreading_eventually_small {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : ℝ, 0 < x → x ≤ delta → f x ≤ b := by
  obtain ⟨s, hs, hsubset⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hf.eventually (gt_mem_nhds hb))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r / 2, by positivity, fun x hx hxr => ?_⟩
  apply le_of_lt
  apply hsubset
  refine ⟨hball ?_, hx⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
  linarith only [hxr, hr]

/-- A fixed positive power is uniformly small below a suitable positive threshold. -/
theorem spreading_power_small {a C b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : ℝ, 0 < x → x ≤ delta → C * x ^ a ≤ b := by
  apply spreading_eventually_small _ hb
  have hc : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
  simpa only [Real.zero_rpow ha.ne', mul_zero] using
    (hc.tendsto.const_mul C).mono_left nhdsWithin_le_nhds

/-- The factor left by dividing the bulk remainder by `gamma` tends to zero. -/
theorem spreading_log_power_small (A C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : ℝ, 0 < x → x ≤ delta →
      C * (Real.sqrt x * |Real.log x| ^ (A + 10)) ≤ b := by
  apply spreading_eventually_small _ hb
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (A + 10)
    (show -(1 : ℝ) / 2 < 0 by norm_num)).tendsto_div_nhds_zero
  have hh : Tendsto (fun x : ℝ => Real.sqrt x * |Real.log x| ^ (A + 10))
      (𝓝[>] 0) (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx'.le,
      div_inv_eq_mul, Real.sqrt_eq_rpow, mul_comm]
  simpa only [mul_zero] using hh.const_mul C

/-- Absorb the bulk remainder and divide by the positive fluctuation and log factors. -/
theorem spreading_fit_absorb {gamma A c C D Q : ℝ}
    (hg : 0 < gamma) (hlog : 0 < |Real.log gamma|) (hC : 0 < C)
    (hsmall : C * (Real.sqrt gamma * |Real.log gamma| ^ (A + 10)) ≤ c / 2)
    (hlower : c * gamma ≤ Q)
    (hupper : Q ≤ C * Real.sqrt gamma * |Real.log gamma| ^ A *
      (|Real.log gamma| ^ (2 : ℕ) * D + gamma * |Real.log gamma| ^ (10 : ℕ))) :
    (c / (2 * C)) * Real.sqrt gamma * |Real.log gamma| ^ (-(A + 2)) ≤ D := by
  let l := |Real.log gamma|
  let s := Real.sqrt gamma
  have hs : 0 < s := Real.sqrt_pos.2 hg
  have hden : 0 < C * s * l ^ (A + 2) :=
    mul_pos (mul_pos hC hs) (Real.rpow_pos_of_pos hlog _)
  have hsq : s * s = gamma := Real.mul_self_sqrt hg.le
  have hmain : C * s * l ^ A * (l ^ (2 : ℕ) * D) = (C * s * l ^ (A + 2)) * D := by
    rw [Real.rpow_add hlog, Real.rpow_two]
    ring
  have herr : C * s * l ^ A * (gamma * l ^ (10 : ℕ)) =
      (C * (s * l ^ (A + 10))) * gamma := by
    rw [Real.rpow_add hlog, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hrem := mul_le_mul_of_nonneg_right hsmall hg.le
  have htotal := hlower.trans hupper
  rw [mul_add, hmain, herr] at htotal
  have hhalf : c / 2 * gamma ≤ (C * s * l ^ (A + 2)) * D :=
    by linarith only [htotal, hrem]
  change c / (2 * C) * s * l ^ (-(A + 2)) ≤ D
  have hdiv : (c / 2 * gamma) / (C * s * l ^ (A + 2)) ≤ D :=
    (div_le_iff₀ hden).2 (by simpa only [mul_comm D] using hhalf)
  refine le_trans (le_of_eq ?_) hdiv
  apply (eq_div_iff hden.ne').2
  rw [Real.rpow_neg hlog.le]
  calc
    _ = c / 2 * (s * s) := by
      field_simp [hC.ne', (Real.rpow_pos_of_pos hlog (A + 2)).ne']
      rfl
    _ = _ := congrArg (fun x => c / 2 * x) hsq

end SpontaneousStochasticity.SpreadingTheorem
