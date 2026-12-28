module

public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.RetainedSums
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # The retained versions of the signed block coefficients -/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Filter Homogenization
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

private theorem retainedShellPartial_eq_sum_Ioc (b : ℤ) (omitted flip : Finset ℤ)
    (N : ℕ) (j : ShellSequence d) (x : Vec d) :
    retainedShellPartial b omitted flip N j x =
      ∑ k ∈ Finset.Ioc (b - (N : ℤ)) b, retainedShellWeight omitted flip k • j k x := by
  let J (k : ℤ) := ShellField.scale (retainedShellWeight omitted flip k) (j k)
  have he := congrArg (fun f : RegCoeffField d => f x) (finiteLowerCutoff_eq_sum_range_desc b N J)
  change finiteShellIncrement J (b - (N : ℤ)) b x = _ at he
  rw [finiteShellIncrement_eq_sum] at he
  rw [retainedShellPartial_apply]
  simpa only [RegCoeffField.finset_sum_apply, shellReg, ShellField.forgetShell_apply, J,
    ShellField.scale_apply] using he.symm

private theorem retainedBandPartial_eq (a c b : ℤ) (hc : c ≤ b) (N : ℕ)
    (hN : b - (N : ℤ) ≤ a) (flip : Bool) (j : ShellSequence d) (x : Vec d) :
    retainedShellPartial b (if flip then ∅ else Finset.Ioc a c)
      (if flip then Finset.Ioc a c else ∅) N j x =
      retainedShellPartial b ∅ ∅ N j x -
        (if flip then (2 : ℝ) else 1) • finiteShellIncrement j a c x := by
  let band := Finset.Ioc a c
  let all := Finset.Ioc (b - (N : ℤ)) b
  let w : ℝ := if flip then 2 else 1
  have hsub : band ⊆ all := by
    intro k hk
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Ioc.mpr ⟨hN.trans_lt hl, hr.trans hc⟩
  have hweight (k : ℤ) :
      retainedShellWeight (if flip then ∅ else band) (if flip then band else ∅) k =
        1 - if k ∈ band then w else 0 := by
    cases flip <;> by_cases hk : k ∈ band <;> norm_num [retainedShellWeight, hk, w]
  have hzero (k : ℤ) : retainedShellWeight ∅ ∅ k = 1 := by
    simp [retainedShellWeight]
  have hsum : (∑ k ∈ all, (if k ∈ band then w else 0) • j k x) =
      w • (∑ k ∈ band, j k x) := by
    rw [Finset.smul_sum]
    have he (k : ℤ) : (if k ∈ band then w else 0) • j k x =
        if k ∈ band then w • j k x else 0 := by
      by_cases hk : k ∈ band <;> simp [hk]
    simp_rw [he, ← Finset.sum_filter]
    congr 1
    ext k
    exact ⟨fun hk => (Finset.mem_filter.mp hk).2, fun hk => Finset.mem_filter.mpr ⟨hsub hk, hk⟩⟩
  rw [retainedShellPartial_eq_sum_Ioc, retainedShellPartial_eq_sum_Ioc, finiteShellIncrement_eq_sum]
  change (∑ k ∈ all, retainedShellWeight (if flip then ∅ else band)
      (if flip then band else ∅) k • j k x) =
    (∑ k ∈ all, retainedShellWeight ∅ ∅ k • j k x) - w • (∑ k ∈ band, j k x)
  simp only [hweight, hzero, sub_smul, one_smul, Finset.sum_sub_distrib]
  change _ - (∑ k ∈ all, (if k ∈ band then w else 0) • j k x) = _
  rw [hsum]

private theorem retainedShellPartial_regular_tendsto (hg : 0 < gamma) (j : OmegaReg d gamma)
    (b : ℤ) (omitted flip : Finset ℤ) (x : Vec d) :
    Tendsto (fun N => retainedShellPartial b omitted flip N j.1 x) atTop
      (𝓝 (retainedShellSum b omitted flip j.1 x)) := by
  rw [retainedShellSum_apply_of_omegaReg hg j]
  exact (tendstoLocallyUniformlyOn_univ.mpr
    (retainedShellPartial_tendstoLocallyUniformly hg j b omitted flip)).tendsto_at (Set.mem_univ x)

/-- On the regularity event omission subtracts the lower band once and
sign reversal subtracts it twice from the full upper cutoff. -/
theorem retainedShellSum_band_eq (hg : 0 < gamma) (j : OmegaReg d gamma)
    (a c b : ℤ) (hc : c ≤ b) (flip : Bool) (x : Vec d) :
    retainedShellSum b (if flip then ∅ else Finset.Ioc a c)
      (if flip then Finset.Ioc a c else ∅) j.1 x =
      cutoff b (Gauge.cutoffSampleOfOmegaReg hg j) x -
        (if flip then (2 : ℝ) else 1) • finiteShellIncrement j.1 a c x := by
  have h := retainedShellPartial_regular_tendsto hg j b
    (if flip then ∅ else Finset.Ioc a c) (if flip then Finset.Ioc a c else ∅) x
  have h' := (retainedShellPartial_regular_tendsto hg j b ∅ ∅ x).sub
    (tendsto_const_nhds (x := (if flip then (2 : ℝ) else 1) • finiteShellIncrement j.1 a c x))
  have he : (fun N => retainedShellPartial b ∅ ∅ N j.1 x -
        (if flip then (2 : ℝ) else 1) • finiteShellIncrement j.1 a c x) =ᶠ[atTop]
      (fun N => retainedShellPartial b (if flip then ∅ else Finset.Ioc a c)
        (if flip then Finset.Ioc a c else ∅) N j.1 x) := by
    filter_upwards [eventually_ge_atTop (b - a).toNat] with N hN
    exact (retainedBandPartial_eq a c b hc N (by omega) flip j.1 x).symm
  rw [← retainedShellSum_eq_abk_cutoff hg j]
  exact tendsto_nhds_unique h (h'.congr' he)

/-- The neutral coefficient is realized by omitting the lower band. -/
theorem neutralBlockCoefficient_eq_retained (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h) (j : OmegaReg d gamma) (x : Vec d) :
    neutralBlockCoefficient hg nu m h h0 j x =
      nu • (1 : Mat d) + retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ j.1 x := by
  have he := retainedShellSum_band_eq hg j m (m + h0) (m + h) (by omega) false x
  simp only [Bool.false_eq_true, ite_false, one_smul] at he
  rw [he, neutralBlockCoefficient, coefficientCutoff_apply]
  let ω := Gauge.cutoffSampleOfOmegaReg hg j
  have hcut : cutoff (m + h) ω x - cutoff (m + h0) ω x =
      finiteShellIncrement j.1 (m + h0) (m + h) x :=
    cutoff_sub_cutoff_eq_finiteShellIncrement ω (by omega) x
  have hlo : cutoff (m + h0) ω x - cutoff m ω x = finiteShellIncrement j.1 m (m + h0) x :=
    cutoff_sub_cutoff_eq_finiteShellIncrement ω (by omega) x
  rw [← hcut, ← hlo]
  abel

/-- The negative coefficient is realized by flipping exactly the lower band. -/
theorem negativeBlockCoefficient_eq_retained (hg : 0 < gamma) (nu : ℝ)
    (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h) (j : OmegaReg d gamma) (x : Vec d) :
    negativeBlockCoefficient hg nu m h h0 j x =
      nu • (1 : Mat d) + retainedShellSum (m + h) ∅ (Finset.Ioc m (m + h0)) j.1 x := by
  have he := retainedShellSum_band_eq hg j m (m + h0) (m + h) (by omega) true x
  have hn := retainedShellSum_band_eq hg j m (m + h0) (m + h) (by omega) false x
  simp only [ite_true] at he
  simp only [Bool.false_eq_true, ite_false, one_smul] at hn
  rw [negativeBlockCoefficient, neutralBlockCoefficient_eq_retained hg nu m h h0 hh0 hh j x, hn, he]
  rw [two_smul]
  abel

end SpontaneousStochasticity.Blocks
