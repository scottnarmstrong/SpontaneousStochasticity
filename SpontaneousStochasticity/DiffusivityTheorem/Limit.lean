module

public import SpontaneousStochasticity.Interfaces.Diffroot
public import SpontaneousStochasticity.Interfaces.Iterate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.DiffusivityTheorem.Calculus
import Homogenization.Sobolev.WeakDerivatives
import Mathlib.Tactic.Linarith

/-! # The right limit of the effective diffusivity

Convert the normalized sensitivity to an integrable derivative on each
positive viscosity interval, then use the uniform viscous size comparison
to show that the right limit is positive and normalize the convergence rate.
-/

public section

namespace SpontaneousStochasticity.DiffusivityTheorem

open Filter MeasureTheory Set Homogenization Interfaces
open scoped ENNReal Topology

private theorem cutoffPairingRegularityConstant_exists (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg, Common.isCutoffPairingRegularityConstant d cstar Creg := by
  obtain ⟨kC, C1, Creg, gamma0, h⟩ := CutoffRegularity.cutoff_regularity d cstar hcstar
  exact ⟨Creg, kC, C1, gamma0, h⟩

private theorem cutoffProfile_eq_amplitude {cstar gamma : ℝ} (hcstar : 0 < cstar)
    (hgamma : 0 < gamma) (m : ℤ) (nu : ℝ) :
    Real.sqrt (nu ^ 2 + cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ))) =
      Real.sqrt (nu ^ 2 + (Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) ^ 2) := by
  have he : gamma * (m : ℝ) * (2 : ℕ) = 2 * gamma * (m : ℝ) := by
    push_cast
    ring
  rw [mul_pow, Real.sq_sqrt (div_nonneg hcstar.le hgamma.le), div_eq_mul_inv,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ 2, he]

private theorem diffusivity_bounds_of_relative {sigma D nu eta : ℝ}
    (hs : 0 < sigma) (hD : 0 < D) (hnu : 0 ≤ nu) (hnuD : nu ≤ D)
    (heta : eta ≤ 1 / 3)
    (h : |sigma - Real.sqrt (nu ^ 2 + D ^ 2)| ≤ eta * sigma) :
    D / 2 ≤ sigma ∧ sigma ≤ 4 * D := by
  have hlow : D ≤ Real.sqrt (nu ^ 2 + D ^ 2) := by
    calc
      D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD.le).symm
      _ ≤ Real.sqrt (nu ^ 2 + D ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg nu))
  have hhigh : Real.sqrt (nu ^ 2 + D ^ 2) ≤ 2 * D := by
    have hsq := pow_le_pow_left₀ hnu hnuD 2
    calc
      Real.sqrt (nu ^ 2 + D ^ 2) ≤ Real.sqrt ((2 * D) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hsq, sq_nonneg D])
      _ = 2 * D := Real.sqrt_sq (by positivity)
  have he := mul_le_mul_of_nonneg_right heta hs.le
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [he, hl, hu, hlow, hhigh, hD]

private theorem diffusivity_power_bound {D s ν k C y : ℝ} (hD : 0 < D)
    (hs : 0 < s) (hν : 0 < ν) (hk : 0 < k) (hC : 0 ≤ C)
    (hlo : D / 2 ≤ s) (hhi : s ≤ 4 * D)
    (h : ν * |y| / s ≤ C * (ν / s) ^ k) :
    |y| ≤ (4 * C * (2 : ℝ) ^ k) * D ^ (1 - k) * ν ^ (k - 1) := by
  have hratio : ν / s ≤ 2 * (ν / D) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs hD]
    calc
      ν * D ≤ ν * (2 * s) := mul_le_mul_of_nonneg_left (by linarith only [hlo]) hν.le
      _ = (2 * ν) * s := by ring
  have hpow := Real.rpow_le_rpow (div_nonneg hν.le hs.le) hratio hk.le
  have hnormalized : |y| ≤ C * (ν / s) ^ k * s / ν := by
    apply (le_div_iff₀ hν).2
    rw [mul_comm |y|]
    exact (div_le_iff₀ hs).1 h
  calc
    |y| ≤ C * (ν / s) ^ k * s / ν := hnormalized
    _ ≤ C * (2 * (ν / D)) ^ k * (4 * D) / ν := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hhi hs.le (by positivity)) hν.le
    _ = (4 * C * (2 : ℝ) ^ k) * D ^ (1 - k) * ν ^ (k - 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hν.le hD.le),
        Real.div_rpow hν.le hD.le, Real.rpow_sub hD, Real.rpow_one,
        Real.rpow_sub hν, Real.rpow_one]
      ring

/-- Derivative integrability and the uniform power bound for the effective diffusivity. -/
theorem effectiveDiffusivity_integrable_cond (h_rate : Iterate.rateSensitivityStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 B k : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < B ∧ 0 < k ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (m : ℤ),
          let D := Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))
          let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
          (∀ v ∈ Ioi 0, DifferentiableAt ℝ S v) ∧
          (∀ v ∈ Ioc 0 D, D / 2 ≤ S v ∧ S v ≤ 4 * D) ∧
          (∀ v ∈ Ioc 0 D, |deriv S v| ≤ B * D ^ (1 - k) * v ^ (k - 1)) ∧
          IntervalIntegrable (deriv S) volume 0 D := by
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_two hd
  let _ : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨Creg, hCreg⟩ := cutoffPairingRegularityConstant_exists d cstar hcstar
  obtain ⟨k, C, gr, hk, hC, hgr, hg32, hr⟩ := h_rate d cstar hd hcstar Creg hCreg
  obtain ⟨gs, _, hgs, _, _, hsize⟩ := ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  let B := 4 * C * (2 : ℝ) ^ k
  refine ⟨min gr gs, B, k, lt_min hgr hgs, (min_le_left _ _).trans hg32,
    by dsimp only [B]; positivity, hk, ?_⟩
  intro gamma hgamma hgamma0 P hP m D S
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 (div_pos hcstar hgamma))
    (Real.rpow_pos_of_pos (by norm_num) _)
  let i : Fin d := ⟨0, hdpos⟩
  have hdiff (v : ℝ) (hv : v ∈ Ioi 0) : DifferentiableAt ℝ S v :=
    (Diffstat.effectiveDiffusivity_hasDerivAt_energy hP m ⟨v, hv⟩
      (basisVec i) (vecNormSq_basisVec i)).1.differentiableAt
  obtain ⟨heta, hrelative⟩ := hsize gamma hgamma
    (hgamma0.trans (min_le_right _ _)) P hP
  have hbounds (v : ℝ) (hv : v ∈ Ioc 0 D) : D / 2 ≤ S v ∧ S v ≤ 4 * D := by
    change 0 < v ∧ v ≤ D at hv
    have h := hrelative m ⟨v, hv.1⟩
    rw [cutoffProfile_eq_amplitude hcstar hgamma] at h
    simpa only [S, dite_eq_left hv.1] using
      diffusivity_bounds_of_relative (effectiveDiffusivity P hP m ⟨v, hv.1⟩).2
        hD hv.1.le hv.2 heta h
  have hbound (v : ℝ) (hv : v ∈ Ioc 0 D) :
      |deriv S v| ≤ B * D ^ (1 - k) * v ^ (k - 1) := by
    have hv0 : 0 < v := hv.1
    let ν : Ioi (0 : ℝ) := ⟨v, hv0⟩
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
    have h := hr gamma hgamma (hgamma0.trans (min_le_left _ _)) P hP m ν
    have hnonneg : 0 ≤ C * (v / s) ^ k := by positivity
    have hrate := (ENNReal.ofReal_le_ofReal_iff hnonneg).1 ((le_add_right le_rfl).trans h)
    unfold Contract.cutoffSensitivity at hrate
    change v * |derivWithin S (Ioi 0) v| / s ≤ C * (v / s) ^ k at hrate
    rw [derivWithin_of_isOpen isOpen_Ioi hv0] at hrate
    have hb : D / 2 ≤ s ∧ s ≤ 4 * D := by
      have hS : S v = s := dite_eq_left hv0
      rw [← hS]
      exact hbounds v hv
    exact diffusivity_power_bound hD hs hv0 hk hC.le hb.1 hb.2 hrate
  exact ⟨hdiff, hbounds, hbound, intervalIntegrable_deriv_of_power_bound hD.le hk hbound⟩

private theorem diffusivity_rate_renormalize {D s v k B : ℝ} (hD : 0 < D)
    (hs : 0 < s) (hv : 0 < v) (hk : 0 < k) (hB : 0 ≤ B)
    (hlo : D / 2 ≤ s) (hhi : s ≤ 4 * D) :
    B * D ^ (1 - k) / k * v ^ k ≤ (2 * (B / k) * (4 : ℝ) ^ k) * s * (v / s) ^ k := by
  have hratio : v / D ≤ 4 * (v / s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hD hs]
    calc
      v * s ≤ v * (4 * D) := mul_le_mul_of_nonneg_left hhi hv.le
      _ = (4 * v) * D := by ring
  have hpow := Real.rpow_le_rpow (div_nonneg hv.le hD.le) hratio hk.le
  calc
    B * D ^ (1 - k) / k * v ^ k = (B / k) * D * (v / D) ^ k := by
      rw [Real.rpow_sub hD, Real.rpow_one, Real.div_rpow hv.le hD.le]
      ring
    _ ≤ (B / k) * (2 * s) * (4 * (v / s)) ^ k :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlo]) (div_nonneg hB hk.le))
        hpow (Real.rpow_nonneg (div_nonneg hv.le hD.le) _) (by positivity)
    _ = (2 * (B / k) * (4 : ℝ) ^ k) * s * (v / s) ^ k := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hv.le hs.le)]
      ring

/-- Positive right limits and their convergence rate. Conditional on the
rate sensitivity statement. -/
theorem effectiveDiffusivity_limit_rate_cond (h_rate : Iterate.rateSensitivityStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 k C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < k ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) (m : ℤ),
          let D := Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))
          ∃ s : ℝ, Diffroot.isInviscidEffectiveDiffusivity P hP m s ∧
            D / 2 ≤ s ∧ s ≤ 4 * D ∧
            ∀ ν : Ioi (0 : ℝ), ν.1 ≤ D →
              |(effectiveDiffusivity P hP m ν : ℝ) - s| ≤ C * s * (ν.1 / s) ^ k := by
  obtain ⟨g, B, k, hg, hg32, hB, hk, h⟩ :=
    effectiveDiffusivity_integrable_cond h_rate d hd cstar hcstar
  refine ⟨g, k, 2 * (B / k) * (4 : ℝ) ^ k, hg, hg32, hk, by positivity, ?_⟩
  intro gamma hgamma hsmall P hP m D
  let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 (div_pos hcstar hgamma))
    (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨hdiff, hsize, hbound, _⟩ := h gamma hgamma hsmall P hP m
  obtain ⟨s, hs, hrate⟩ := exists_rightLimit_of_deriv_power_bound hD
    (mul_nonneg hB.le (Real.rpow_nonneg hD.le _)) hk hdiff hbound
  have hsmall' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 D :=
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds)).mono
      fun _ hx => ⟨hx.1, hx.2.le⟩
  have hlo : D / 2 ≤ s := ge_of_tendsto hs (hsmall'.mono fun v hv => (hsize v hv).1)
  have hhi : s ≤ 4 * D := le_of_tendsto hs (hsmall'.mono fun v hv => (hsize v hv).2)
  have hspos : 0 < s := (half_pos hD).trans_le hlo
  refine ⟨s, ⟨hspos, ?_⟩, hlo, hhi, fun ν hν => ?_⟩
  · have hcoe : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ)
        (comap Subtype.val (𝓝[>] 0)) (𝓝[>] 0) := tendsto_comap
    exact (hs.comp hcoe).congr fun ν => dite_eq_left ν.2
  · have hb := (hrate ν.1 ⟨ν.2, hν⟩).trans
      (diffusivity_rate_renormalize hD hspos ν.2 hk hB.le hlo hhi)
    change |S ν.1 - s| ≤ _ at hb
    have hv : 0 < (ν : ℝ) := ν.2
    have hS : S ν.1 = (effectiveDiffusivity P hP m ν : ℝ) := dite_eq_left hv
    rw [hS] at hb
    exact hb

end SpontaneousStochasticity.DiffusivityTheorem
