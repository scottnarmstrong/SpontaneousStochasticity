module

public import SpontaneousStochasticity.Interfaces.Diffroot
public import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.ABKHomogenization.Covariance
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.DiffusivityTheorem.Limit

/-! # Inviscid effective diffusivity

Pass through the exact viscous scale covariance and the relative comparison
with the explicit viscous profile after constructing the positive right limit.
-/

public section

namespace SpontaneousStochasticity.DiffusivityTheorem

open Filter MeasureTheory Set Interfaces
open scoped Topology

theorem positiveViscosity_rightLimitFilter_neBot :
    NeBot (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨x, hx, hxt⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin ht)
  exact ⟨⟨x, hx⟩, hxt⟩

theorem effectiveDiffusivity_limit_scaling {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) {s s₀ : ℝ}
    (hm : Diffroot.isInviscidEffectiveDiffusivity P hP m s)
    (h₀ : Diffroot.isInviscidEffectiveDiffusivity P hP 0 s₀) :
    s = (3 : ℝ) ^ (gamma * (m : ℝ)) * s₀ := by
  let L : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] 0)
  let a := (3 : ℝ) ^ (-gamma * (m : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  let scale (v : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨a * v.1, mul_pos ha v.2⟩
  have hcoe : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) L (𝓝[>] 0) := tendsto_comap
  have hs : Tendsto scale L L := by
    apply tendsto_comap_iff.2
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun v => (scale v).2⟩
    simpa only [Function.comp_def, scale, mul_zero] using
      (hcoe.mono_right nhdsWithin_le_nhds).const_mul a
  have ht := (h₀.2.comp hs).const_mul ((3 : ℝ) ^ (gamma * (m : ℝ)))
  exact tendsto_nhds_unique' positiveViscosity_rightLimitFilter_neBot hm.2
    (ht.congr fun v => (ABKHomogenization.effectiveDiffusivity_scaling P hP m v).symm)

theorem effectiveDiffusivity_limit_relative {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {s C : ℝ} (hs : Diffroot.isInviscidEffectiveDiffusivity P hP 0 s)
    (h : ∀ ν : Ioi (0 : ℝ),
      |(effectiveDiffusivity P hP 0 ν : ℝ) -
        Real.sqrt (ν.1 ^ 2 + cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (0 : ℝ)))| ≤
        C * Real.sqrt gamma * |Real.log gamma| * (effectiveDiffusivity P hP 0 ν : ℝ)) :
    |s - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s := by
  let L : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] 0)
  have hcoe : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) L (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hp : Tendsto (fun ν : Ioi (0 : ℝ) => Real.sqrt (ν.1 ^ 2 + cstar / gamma))
      L (𝓝 (Real.sqrt (cstar / gamma))) := by
    simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((hcoe.pow 2).add_const (cstar / gamma)))
  exact le_of_tendsto_of_tendsto' (hb := positiveViscosity_rightLimitFilter_neBot) (hs.2.sub hp).abs
    (hs.2.const_mul (C * Real.sqrt gamma * |Real.log gamma|)) (fun ν => by
      simpa only [mul_zero, Real.rpow_zero, mul_one, div_eq_mul_inv] using h ν)

/-- The inviscid diffusivity statement. -/
theorem _root_.SpontaneousStochasticity.Interfaces.Diffroot.diffusivityStmt_cond
    (h_rate : Iterate.rateSensitivityStmt) : Diffroot.diffusivityStmt := by
  intro d hd cstar hcstar
  obtain ⟨gr, k, Cr, hgr, hg32, hk, _, hlimit⟩ :=
    effectiveDiffusivity_limit_rate_cond h_rate d hd cstar hcstar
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

end SpontaneousStochasticity.DiffusivityTheorem
