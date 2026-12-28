module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import Algsuperdiff.Section3.Cutoff.Limit
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Model.OmegaReg.Invariance
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section5.Support.VecGauge
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import SpontaneousStochasticity.Viscous.Data.Series

/-! # The ABK upper cutoff on the regularity event -/

public section

namespace SpontaneousStochasticity.Gauge

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Support Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem operatorNorm_le_entrywise (M : Mat d) :
    matrixOperatorNorm M ≤ (d : ℝ) ^ 2 * ‖M‖ := by
  calc
    matrixOperatorNorm M ≤ ∑ i, ∑ k, |M i k| := by
      simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries M 0
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, ‖M‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm M
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ring

private theorem localCubeControl_le_of_ball_bound (ell : ℤ) (J : ShellField d)
    {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hk : Real.sqrt d * (‖cubeCenter (originCube d ell)‖ + cubeRadius (originCube d ell)) <
      (2 : ℝ) ^ k)
    (h : ∀ x : Vec d, vecNorm x < (2 : ℝ) ^ k → matrixOperatorNorm (J x) ≤ B) :
    localCubeControl ell J ≤ B := by
  unfold localCubeControl ShellField.unitCubeValueNorm
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨_ | x, rfl⟩
  · exact hB
  · rw [ShellField.unitCubeValueAtIndex, ShellField.spatialScale_apply]
    apply h
    have hx : cubeScaleFactor (originCube d ell) • x.1 ∈ openCubeSet (originCube d ell) := by
      rw [openCubeSet_originCube_eq_smul_originCube_zero]
      exact ⟨x.1, x.2, rfl⟩
    rw [← ball_cubeCenter_eq_openCubeSet, Metric.mem_ball, dist_eq_norm] at hx
    refine ((vecNorm_le_sqrt_dim_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_
      (Real.sqrt_nonneg _))).trans_lt hk
    let y := cubeScaleFactor (originCube d ell) • x.1
    let z := cubeCenter (originCube d ell)
    calc
      ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ _ := by simpa only [add_comm] using add_le_add_right hx.le ‖z‖

/-- Regularity implies the deterministic lower-tail summability condition of ABK. -/
theorem lowerTailGood_of_omegaReg (hgamma : 0 < gamma) (j : OmegaReg d gamma) :
    LowerTailGood j.1 := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  intro ell m
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (Real.sqrt d * (‖cubeCenter (originCube d ell)‖ + cubeRadius (originCube d ell))) one_lt_two
  let A := (d : ℝ) ^ 2 * C * (3 : ℝ) ^ (gamma * (m : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let b : ℝ := 1 + (k : ℝ) + (m.natAbs : ℝ)
  let w (r : ℕ) := A * ((b + r) * (3 : ℝ) ^ (-gamma * (r : ℝ)))
  have hw : Summable w := (Viscous.anchoredStream_summable_shellWeight
    (neg_neg_of_pos hgamma) b).mul_left A
  have hle (r : ℕ) : localCubeControl ell (j.1 (m - (r : ℤ))) ≤ w r := by
    refine localCubeControl_le_of_ball_bound ell _ (by dsimp [w, b]; positivity) hk ?_
    intro x hx
    have habs : (m - (r : ℤ)).natAbs ≤ m.natAbs + r := by
      simpa only [sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_natCast] using
        (Int.natAbs_add_le m (-(r : ℤ)))
    have hcast : ((m - (r : ℤ)).natAbs : ℝ) ≤ (m.natAbs : ℝ) + (r : ℝ) := by
      exact_mod_cast habs
    have hsqrt : Real.sqrt (1 + (k : ℝ) + (m - (r : ℤ)).natAbs) ≤ b + r := by
      refine (Real.sqrt_le_self_iff.2 (Or.inr ?_)).trans ?_
      · exact le_add_of_nonneg_right (by positivity) |>.trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · dsimp [b]
        linarith only [hcast]
    have hpow : (3 : ℝ) ^ (gamma * ((m - (r : ℤ) : ℤ) : ℝ)) =
        (3 : ℝ) ^ (gamma * (m : ℝ)) * (3 : ℝ) ^ (-gamma * (r : ℝ)) := by
      rw [Int.cast_sub, Int.cast_natCast, mul_sub, sub_eq_add_neg,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_mul]
    calc
      matrixOperatorNorm (j.1 (m - (r : ℤ)) x) ≤ (d : ℝ) ^ 2 * ‖j.1 (m - (r : ℤ)) x‖ :=
        operatorNorm_le_entrywise _
      _ ≤ (d : ℝ) ^ 2 * (C * Real.sqrt (1 + (k : ℝ) + (m - (r : ℤ)).natAbs) *
          (3 : ℝ) ^ (gamma * ((m - (r : ℤ) : ℤ) : ℝ))) := by
        gcongr
        exact (hbound k _ x hx).1
      _ ≤ w r := by
        rw [hpow]
        dsimp [w, A]
        calc
          _ ≤ (d : ℝ) ^ 2 * (C * (b + r) *
              ((3 : ℝ) ^ (gamma * (m : ℝ)) * (3 : ℝ) ^ (-gamma * (r : ℝ)))) := by gcongr
          _ = _ := by ring
  obtain ⟨N, hN⟩ := exists_nat_ge (∑' r, w r)
  refine ⟨N, fun q => ?_⟩
  exact ((Finset.sum_le_sum fun r _ => hle r).trans
    (hw.sum_le_tsum (Finset.range q) fun r _ => (localCubeControl_nonneg ell _).trans (hle r))).trans hN

/-- Regard a regular sample as a sample for the genuine ABK cutoff. -/
@[expose] def cutoffSampleOfOmegaReg (hgamma : 0 < gamma) (j : OmegaReg d gamma) :
    CutoffSample d :=
  ⟨j.1, lowerTailGood_of_omegaReg hgamma j⟩

/-- Translation restricted to the common regularity event. -/
@[expose] noncomputable def translateOmegaReg (v : Vec d) (j : OmegaReg d gamma) :
    OmegaReg d gamma :=
  ⟨ShellField.translateSequence v j.1, (Model.omegaReg_translate_iff v j.1).2 j.2⟩

/-- Dilation restricted to the common regularity event. -/
@[expose] noncomputable def dilateOmegaReg (l : ℤ) (j : OmegaReg d gamma) :
    OmegaReg d gamma :=
  ⟨Shell.dilate gamma l j.1, (Model.omegaReg_dilate_iff l j.1).2 j.2⟩

/-- Whole-sequence negation restricted to the common regularity event. -/
@[expose] noncomputable def negateOmegaReg (j : OmegaReg d gamma) : OmegaReg d gamma :=
  ⟨ShellField.negateSequence j.1, (Model.omegaReg_signInvariant j.1).2 j.2⟩

/-- The upper cutoff commutes with translation, on the common regularity event. -/
theorem cutoff_translate_omegaReg (hgamma : 0 < gamma) (j : OmegaReg d gamma)
    (v : Vec d) (m : ℤ) (x : Vec d) :
    cutoff m (cutoffSampleOfOmegaReg hgamma (translateOmegaReg v j)) x =
      cutoff m (cutoffSampleOfOmegaReg hgamma j) (x + v) := by
  have he : cutoffSampleOfOmegaReg hgamma (translateOmegaReg v j) =
      translateCutoffSample v (cutoffSampleOfOmegaReg hgamma j) := Subtype.ext rfl
  rw [he, cutoff_translateCutoffSample]
  rfl

/-- Dilation shifts the upper cutoff level by the same integer. -/
theorem cutoff_dilate_omegaReg (hgamma : 0 < gamma) (j : OmegaReg d gamma)
    (l m : ℤ) (x : Vec d) :
    cutoff m (cutoffSampleOfOmegaReg hgamma (dilateOmegaReg l j)) x =
      (3 : ℝ) ^ (-gamma * (l : ℝ)) •
        cutoff (m + l) (cutoffSampleOfOmegaReg hgamma j) ((3 : ℝ) ^ l • x) := by
  ext i k
  rw [cutoff_apply_entry, Matrix.smul_apply, smul_eq_mul, cutoff_apply_entry, ← tsum_mul_left]
  apply tsum_congr
  intro r
  change Shell.dilate gamma l j.1 (m - (r : ℤ)) x i k = _
  rw [Shell.dilate_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (m - (r : ℤ)) + l = (m + l) - (r : ℤ) by omega]
  rfl

/-- The upper cutoff is odd in the shell sequence. -/
theorem cutoff_negate_omegaReg (hgamma : 0 < gamma) (j : OmegaReg d gamma)
    (m : ℤ) (x : Vec d) :
    cutoff m (cutoffSampleOfOmegaReg hgamma (negateOmegaReg j)) x =
      -cutoff m (cutoffSampleOfOmegaReg hgamma j) x := by
  have he : cutoffSampleOfOmegaReg hgamma (negateOmegaReg j) =
      negateCutoffSample (cutoffSampleOfOmegaReg hgamma j) := Subtype.ext rfl
  rw [he, cutoff_negateCutoffSample, Algsuperdiff.Probability.negReg_apply]

end SpontaneousStochasticity.Gauge
