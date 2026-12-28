module

public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Algsuperdiff.Section3.Cutoff.Limit
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import Algsuperdiff.Section3.Cutoff.HighMoments
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Agreement of local, global, and ABK cutoff sums -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization Homogenization.Book.Ch02 Filter
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

/-- The descending truncation and the interval truncation contain exactly
the same shells. -/
theorem localCutoffPartial_eq_sum_range (U : Set (Vec d)) (m : ℤ)
    (N : ℕ) (j : ShellSequence d) (x : closure U) :
    localCutoffPartial U m N j x = ∑ n ∈ Finset.range N, j (m - (n : ℤ)) x.1 := by
  ext i k
  rw [localCutoffPartial_apply, Matrix.sum_apply]
  exact (Cutoff.finiteLowerCutoff_apply_entry m N j x.1 i k).symm.trans
    (Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc m N j x.1 i k) |>.trans
      (Matrix.sum_apply _ _ _ _).symm

private theorem omegaReg_shell_majorant (hgamma : 0 < gamma) (j : OmegaReg d gamma)
    (m : ℤ) (k : ℕ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ (n : ℕ) (x : Vec d), vecNorm x < (2 : ℝ) ^ k →
      ‖j.1 (m - (n : ℤ)) x‖ ≤ B n := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  let G := fun n : ℕ => (1 + (k : ℝ) + m.natAbs + n) * (3 : ℝ) ^ (-gamma * (n : ℝ))
  have hG : Summable G :=
    Viscous.anchoredStream_summable_shellWeight (neg_neg_of_pos hgamma) _
  refine ⟨fun n => (C * (3 : ℝ) ^ (gamma * (m : ℝ))) * G n, hG.mul_left _, ?_⟩
  intro n x hx
  have hn : (m - (n : ℤ)).natAbs ≤ m.natAbs + n := by
    simpa only [sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_natCast] using
      Int.natAbs_add_le m (- (n : ℤ))
  have hnr : ((m - (n : ℤ)).natAbs : ℝ) ≤ (m.natAbs : ℝ) + (n : ℝ) := by
    exact_mod_cast hn
  have hsqrt : Real.sqrt (1 + (k : ℝ) + (m - (n : ℤ)).natAbs) ≤
      1 + (k : ℝ) + m.natAbs + n := by
    calc
      _ ≤ 1 + (k : ℝ) + (m - (n : ℤ)).natAbs :=
        Real.sqrt_le_self_iff.2 (Or.inr
          (le_add_of_nonneg_right (by positivity : 0 ≤ (k : ℝ) + (m - (n : ℤ)).natAbs)
            |>.trans_eq (by ring)))
      _ ≤ _ := by linarith only [hnr]
  have hpow : (3 : ℝ) ^ (gamma * ((m - (n : ℤ) : ℤ) : ℝ)) =
      (3 : ℝ) ^ (gamma * (m : ℝ)) * (3 : ℝ) ^ (-gamma * (n : ℝ)) := by
    push_cast
    rw [show gamma * ((m : ℝ) - n) = gamma * (m : ℝ) + -gamma * (n : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ C * Real.sqrt (1 + (k : ℝ) + (m - (n : ℤ)).natAbs) *
        (3 : ℝ) ^ (gamma * ((m - (n : ℤ) : ℤ) : ℝ)) :=
      (hbound k (m - (n : ℤ)) x hx).1
    _ ≤ C * (1 + (k : ℝ) + m.natAbs + n) *
        (3 : ℝ) ^ (gamma * ((m - (n : ℤ) : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC) (by positivity)
    _ = _ := by rw [hpow]; dsimp only [G]; ring

private theorem localCutoff_eq_tsum_of_summable_bound (U : Set (Vec d))
    [CompactSpace (closure U)] (j : ShellSequence d) (m : ℤ) (x : closure U)
    {B : ℕ → ℝ} (hB : Summable B)
    (hbound : ∀ (n : ℕ) (y : Vec d), y ∈ closure U → ‖j (m - (n : ℤ)) y‖ ≤ B n) :
    localCutoff U m j x = ∑' n : ℕ, j (m - (n : ℤ)) x.1 := by
  have hu : TendstoUniformlyOn
      (fun N (y : Vec d) => ∑ n ∈ Finset.range N, j (m - (n : ℤ)) y)
      (fun y => ∑' n : ℕ, j (m - (n : ℤ)) y) atTop (closure U) :=
    tendstoUniformlyOn_tsum_nat hB hbound
  have hc : ContinuousOn (fun y => ∑' n : ℕ, j (m - (n : ℤ)) y) (closure U) :=
    hu.continuousOn (Eventually.of_forall fun N =>
      (continuous_finsetSum (Finset.range N) fun n _ => (j (m - (n : ℤ))).1.1.continuous
      ).continuousOn).frequently
  let f : C(closure U, Mat d) := ⟨_, continuousOn_iff_continuous_domRestrict.1 hc⟩
  have ht : Tendsto (fun N => localCutoffPartial U m N j) atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.2
    change TendstoUniformly (fun N y => localCutoffPartial U m N j y)
      (fun y : closure U => ∑' n : ℕ, j (m - (n : ℤ)) y.1) atTop
    simpa only [localCutoffPartial_eq_sum_range, Function.comp_def] using
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 hu)
  exact congrArg (fun g : C(closure U, Mat d) => g x) (localCutoff_eq_of_tendsto ht)

/-- On the regularity event the local cutoff is the genuine unanchored
lower-infinite series at every point of the closure. -/
theorem localCutoff_eq_tsum_of_omegaReg (U : Set (Vec d)) [CompactSpace (closure U)]
    (hgamma : 0 < gamma) (j : OmegaReg d gamma) (m : ℤ) (x : closure U) :
    localCutoff U m j.1 x = ∑' n : ℕ, j.1 (m - (n : ℤ)) x.1 := by
  have hK : IsCompact (closure U) := isCompact_iff_compactSpace.2 inferInstance
  obtain ⟨k, hk⟩ := Viscous.anchoredStream_compact_subset_dyadic (closure U) hK
  obtain ⟨B, hB, hbound⟩ := omegaReg_shell_majorant hgamma j m k
  exact localCutoff_eq_tsum_of_summable_bound U j.1 m x hB
    (fun n y hy => hbound n y (hk y hy))

private theorem compact_subset_openOriginCube (U : Set (Vec d)) (hU : IsCompact U) :
    ∃ ell : ℤ, U ⊆ openCubeSet (originCube d ell) := by
  obtain ⟨R, hR⟩ := hU.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨n : ℕ, hn⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 3)
  refine ⟨(n : ℤ), fun x hx => ?_⟩
  rw [mem_openCubeSet_originCube_iff, zpow_natCast]
  intro i
  have hi : |x i| ≤ R := (norm_le_pi_norm x i).trans (hR x hx)
  exact ⟨by linarith only [hn, neg_abs_le (x i), hi],
    by linarith only [hn, le_abs_self (x i), hi]⟩

/-- On the ABK convergence carrier the local and global unanchored cutoffs
agree. This identifies the samplewise input of the annealed matrix limit. -/
theorem localCutoff_eq_abk_cutoff (U : Set (Vec d)) [CompactSpace (closure U)]
    (m : ℤ) (j : Cutoff.CutoffSample d) (x : closure U) :
    localCutoff U m j.1 x = Cutoff.cutoff m j x.1 := by
  have hK : IsCompact (closure U) := isCompact_iff_compactSpace.2 inferInstance
  obtain ⟨ell, hell⟩ := compact_subset_openOriginCube (closure U) hK
  let B := fun n : ℕ => Cutoff.localCubeControl ell (j.1 (m - (n : ℤ)))
  have hB : Summable B := Cutoff.summable_cutoffLocalControl ell m j
  have hb (n : ℕ) (y : Vec d) (hy : y ∈ closure U) : ‖j.1 (m - (n : ℤ)) y‖ ≤ B n :=
    (Matrix.norm_le_iff (Cutoff.localCubeControl_nonneg ell _)).2 fun i k => by
      simpa only [Real.norm_eq_abs] using
        Cutoff.abs_entry_le_localCubeControl ell (j.1 (m - (n : ℤ))) (hell hy) i k
  rw [localCutoff_eq_tsum_of_summable_bound U j.1 m x hB hb]
  ext i k
  have hs : Summable (fun n : ℕ => j.1 (m - (n : ℤ)) x.1) :=
    hB.of_norm_bounded fun n => hb n x.1 x.2
  have ht := ((continuous_apply k).comp (continuous_apply i) :
    Continuous (fun A : Mat d => A i k)).tendsto (∑' n : ℕ, j.1 (m - (n : ℤ)) x.1)
  have he := ht.comp hs.hasSum.tendsto_sum_nat
  rw [Cutoff.cutoff_apply_entry]
  have hf : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, j.1 (m - (n : ℤ)) x.1 i k)
      atTop (𝓝 (∑' n : ℕ, j.1 (m - (n : ℤ)) x.1 i k)) := by
    simpa only [Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc] using
      (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry j.2 ell m i k
        ).tendsto_at (hell x.2)
  exact tendsto_nhds_unique
    (by simpa only [Function.comp_def, Matrix.sum_apply] using he) hf

/-- At cutoff zero, the remainder in the anchored stream is exactly the
anchored series of positive shells. -/
theorem anchoredStream_eq_localCutoff_zero_add (U : Set (Vec d))
    [CompactSpace (closure U)] (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : closure U) :
    anchoredStream hgamma j x.1 = localCutoff U 0 j.1 x +
      ∑' n : ℕ, (j.1 ((n : ℤ) + 1) x.1 - j.1 ((n : ℤ) + 1) 0) := by
  rw [localCutoff_eq_tsum_of_omegaReg U hgamma.1, anchoredStream]
  simp only [zero_sub]

end SpontaneousStochasticity.CoarseObservables
