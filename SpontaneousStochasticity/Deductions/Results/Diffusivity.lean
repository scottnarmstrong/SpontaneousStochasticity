module

public import SpontaneousStochasticity.Deductions.Results.Rates
public import SpontaneousStochasticity.DiffusivityTheorem.Root
import all SpontaneousStochasticity.DiffusivityTheorem.Limit
import SpontaneousStochasticity.DiffusivityTheorem.Calculus
import SpontaneousStochasticity.ABKHomogenization.Relative

/-! # The right limit of the effective diffusivity -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter MeasureTheory Set Homogenization Interfaces DiffusivityTheorem
open scoped ENNReal Topology

/-- The pairing regularity witness is taken from the new boundary estimate. -/
theorem regularityWitness (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg, Common.isCutoffPairingRegularityConstant d cstar Creg := by
  obtain ⟨kC, hkC, h⟩ := cutoffRegularity d
  obtain ⟨C1, Creg, gamma0, h⟩ := h cstar hcstar
  exact ⟨Creg, kC, C1, gamma0, hkC, h⟩

/-- The derivative of the effective diffusivity is integrable near zero, with a uniform power bound.
-/
theorem effectiveDiffusivity_integrable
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
  obtain ⟨Creg, hCreg⟩ := regularityWitness d cstar hcstar
  obtain ⟨k, C, gr, hk, hC, hgr, hg32, hr⟩ := sensitivityRate d cstar hd hcstar Creg hCreg
  obtain ⟨gs, _, hgs, _, _, hsize⟩ := ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  let B := 4 * C * (2 : ℝ) ^ k
  refine ⟨min gr gs, B, k, lt_min hgr hgs, (min_le_left _ _).trans hg32,
    by dsimp only [B]; positivity, hk, ?_⟩
  intro gamma hgamma hgamma0 P hP m D S
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 (div_pos hcstar hgamma))
    (Real.rpow_pos_of_pos (by norm_num) _)
  let i : Fin d := ⟨0, hdpos⟩
  have hdiff (v : ℝ) (hv : v ∈ Ioi 0) : DifferentiableAt ℝ S v :=
    (Results.effectiveDiffusivity_hasDerivAt_energy hP m ⟨v, hv⟩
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

/-- Positive right limits and their convergence rate. Using the quantitative derivative bound. -/
theorem effectiveDiffusivity_limit_rate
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
    effectiveDiffusivity_integrable d hd cstar hcstar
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

/-- The effective diffusivities converge as the viscosity tends to zero. The proof uses the
derivative in the viscosity and the regularity in the cutoff. -/
theorem effectiveLimitFromRates : Diffroot.diffusivityStmt := by
  intro d hd cstar hcstar
  obtain ⟨gr, k, Cr, hgr, hg32, hk, _, hlimit⟩ :=
    effectiveDiffusivity_limit_rate d hd cstar hcstar
  obtain ⟨gs, Cs, hgs, _, _, hsize⟩ :=
    ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  refine ⟨⟨min gr gs, lt_min hgr hgs, (min_le_left _ _).trans hg32⟩, k, max Cr Cs, hk, ?_⟩
  rintro gamma ⟨hgamma, hsmall⟩ P hP
  obtain ⟨_, hrel⟩ := hsize gamma hgamma (hsmall.trans (min_le_right _ _)) P hP
  have hlim := hlimit gamma hgamma (hsmall.trans (min_le_left _ _)) P hP
  have huniq (m : ℤ) : ∃! s, Diffroot.isInviscidEffectiveDiffusivity P hP m s := by
    obtain ⟨s, hs, _⟩ := hlim m
    exact ⟨s, hs, fun _ ht => tendsto_nhds_unique' positiveViscosity_rightLimitFilter_neBot ht.2 hs.2⟩
  let s₀ (m : ℤ) : ℝ := Classical.choose (huniq m)
  have hs₀ (m : ℤ) : Diffroot.isInviscidEffectiveDiffusivity P hP m (s₀ m) :=
    (Classical.choose_spec (huniq m)).1
  refine ⟨s₀, fun m => ⟨hs₀ m, effectiveDiffusivity_limit_scaling hP m (hs₀ m) (hs₀ 0)⟩,
    ?_, fun m ν hν => ?_⟩
  · have hb := effectiveDiffusivity_limit_relative hP (hs₀ 0) (by
      intro ν
      simpa only [Int.cast_zero] using hrel 0 ν)
    exact hb.trans (by
      have h := mul_le_mul_of_nonneg_right (le_max_right Cr Cs) (Real.sqrt_nonneg gamma)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (hs₀ 0).1.le)
  · obtain ⟨s, hs, _, _, hrate⟩ := hlim m
    have he : s = s₀ m := (Classical.choose_spec (huniq m)).2 s hs
    rw [he] at hrate
    exact (hrate ν hν).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cr Cs) (hs₀ m).1.le)
      (Real.rpow_nonneg (div_nonneg ν.2.le (hs₀ m).1.le) _))

end SpontaneousStochasticity.Deductions.Results
