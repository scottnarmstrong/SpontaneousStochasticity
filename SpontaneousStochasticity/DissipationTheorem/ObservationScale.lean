module

public import SpontaneousStochasticity.Statements.Defs.HalfEnergyTime
public import SpontaneousStochasticity.Interfaces.Gauss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field

/-! # The observation time and smallness choices for the half-energy bound -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Set
open scoped NNReal Topology

/-- At the observation time the inviscid spreading length equals the prescribed
multiple of the initial support radius. -/
theorem dissipation_observationScale {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < cstar)
    (a ell : {r : ℝ // 0 < r}) :
    let T := halfEnergyTime ⟨gamma, hg.1⟩ ⟨cstar, hc⟩ a ell
    0 < T ∧ inviscidSpreadingLength hg hc T = a.1 * ell.1 := by
  have hexp : 0 < 2 - gamma := by linarith only [hg.2]
  have hR : 0 < a.1 * ell.1 := mul_pos a.2 ell.2
  have hfirst : 0 < Real.sqrt (gamma / cstar) := Real.sqrt_pos.2 (div_pos hg.1 hc)
  have hcancel : Real.sqrt (cstar / gamma) * Real.sqrt (gamma / cstar) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hc.le hg.1.le)]
    rw [show (cstar / gamma) * (gamma / cstar) = 1 by
      field_simp [hc.ne', hg.1.ne']]
    exact Real.sqrt_one
  refine ⟨mul_pos hfirst (Real.rpow_pos_of_pos hR _), ?_⟩
  change Real.rpow
    (Real.sqrt (cstar / gamma) * (Real.sqrt (gamma / cstar) *
      Real.rpow (a.1 * ell.1) (2 - gamma))) (1 / (2 - gamma)) = _
  rw [← mul_assoc, hcancel, one_mul]
  change ((a.1 * ell.1) ^ (2 - gamma)) ^ (1 / (2 - gamma) : ℝ) = _
  rw [← Real.rpow_mul hR.le, mul_one_div_cancel hexp.ne', Real.rpow_one]

/-- Every viscosity allowed by the support radius lies in the applicable
viscous Gaussian window at the observation time. -/
theorem dissipation_observationViscosity {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < cstar)
    (a ell : {r : ℝ // 0 < r}) (ha : 3 ≤ a.1)
    (nu : {r : ℝ // 0 < r}) (hnu : nu.1 ≤ Real.rpow ell.1 gamma) :
    let T := halfEnergyTime ⟨gamma, hg.1⟩ ⟨cstar, hc⟩ a ell
    ∃ m : ℤ, Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc T) m ∧
      nu.1 ≤ Real.rpow 3 (gamma * (m : ℝ)) := by
  intro T
  have hR : inviscidSpreadingLength hg hc T = a.1 * ell.1 :=
    (dissipation_observationScale hg hc a ell).2
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow (mul_pos a.2 ell.2) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨m, ?_, ?_⟩
  · rw [hR]
    exact hm
  · have hlt : 3 * ell.1 < (3 : ℝ) ^ m * 3 := by
      rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact (mul_le_mul_of_nonneg_right ha ell.2.le).trans_lt hm.2
    have hle : ell.1 ≤ (3 : ℝ) ^ m := by linarith only [hlt]
    refine hnu.trans ((Real.rpow_le_rpow ell.2.le hle hg.1.le).trans_eq ?_)
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
    rfl

/-- The spatial constant can be fixed from the dimension and the Gaussian
ball-mass constant before the shell strength is introduced. -/
theorem dissipation_chooseObservationRadius (d : ℕ) (hd : 2 ≤ d) (Cd : ℝ) :
    ∃ a : {r : ℝ // 3 ≤ r}, Cd * (2 / a.1) ^ d ≤ 1 / 8 := by
  have hratio : Tendsto (fun a : ℝ => 2 / a) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
  have hd0 : d ≠ 0 := by omega
  have hterm : Tendsto (fun a : ℝ => Cd * (2 / a) ^ d) atTop (𝓝 0) := by
    simpa only [zero_pow hd0, mul_zero] using (hratio.pow d).const_mul Cd
  obtain ⟨a, ha, herr⟩ :=
    ((eventually_ge_atTop (3 : ℝ)).and (hterm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))).exists
  exact ⟨⟨a, ha⟩, herr.le⟩

/-- Both error terms go to zero at the positive endpoint. Shrinking the cap
leaves a closed upper end in the allowed range. -/
theorem dissipation_chooseGammaCap (d : ℕ) (hd : 2 ≤ d) {c : ℝ}
    (hc : 0 < c) (C : ℝ) (cap : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}) :
    ∃ g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}, g₀.1 ≤ cap.1 ∧
      ∀ g : ℝ, 0 < g → g ≤ g₀.1 →
        C * Real.rpow g ((d : ℝ) / (96 * (d + 1))) +
          Real.exp (-c * Real.rpow g (-(1 : ℝ) / 3) * Real.rpow |Real.log g| (-7)) ≤ 1 / 8 := by
  have hexp : 0 < (d : ℝ) / (96 * (d + 1)) := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hpow : Tendsto (fun g : ℝ => C * Real.rpow g ((d : ℝ) / (96 * (d + 1))))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)).continuousWithinAt (s := Ioi 0)
    change Tendsto (fun g : ℝ => C * g ^ ((d : ℝ) / (96 * (d + 1))))
      (𝓝[Set.Ioi 0] 0) (𝓝 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow hexp.ne', mul_zero] using h.const_mul C
  have hratio := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero 7
    (show -(1 : ℝ) / 3 < 0 by norm_num)).tendsto_div_nhds_zero
  have hpos : ∀ᶠ g : ℝ in 𝓝[Set.Ioi 0] 0,
      0 < Real.rpow |Real.log g| 7 / Real.rpow g (-(1 : ℝ) / 3) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hg
    have hl := Real.log_neg hg.1 hg.2
    exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hl.ne) _)
      (Real.rpow_pos_of_pos hg.1 _)
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hratio, hpos⟩)
  have hlarge : Tendsto
      (fun g : ℝ => Real.rpow g (-(1 : ℝ) / 3) * Real.rpow |Real.log g| (-7))
      (𝓝[Set.Ioi 0] 0) atTop := by
    refine hinv.congr (fun g => ?_)
    change (|Real.log g| ^ (7 : ℝ) / g ^ (-(1 : ℝ) / 3))⁻¹ =
      g ^ (-(1 : ℝ) / 3) * |Real.log g| ^ (-7 : ℝ)
    rw [inv_div, Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
  have htail : Tendsto (fun g : ℝ =>
      Real.exp (-c * Real.rpow g (-(1 : ℝ) / 3) * Real.rpow |Real.log g| (-7)))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simp only [mul_assoc]
    exact Real.tendsto_exp_atBot.comp (hlarge.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hsum := hpow.add htail
  rw [add_zero] at hsum
  obtain ⟨r, hr, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsum.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))
  let a := min cap.1 (r / 2)
  have ha : a ≤ cap.1 := min_le_left _ _
  refine ⟨⟨a, lt_min cap.2.1 (half_pos hr), ha.trans cap.2.2⟩, ha, ?_⟩
  intro g hg hga
  have hgr : g < r := (hga.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  exact (hsmall (show g ∈ Ioo 0 r from ⟨hg, hgr⟩)).le

end SpontaneousStochasticity.DissipationTheorem
