module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import SpontaneousStochasticity.Gauge.Recentered
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Covariance of the anchored stream, with the additive constants -/

public section

namespace SpontaneousStochasticity.Gauge

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Filter Homogenization
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

private theorem smooth_translate (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (v x : Vec d) :
    Viscous.anchoredStream_smooth (translateOmegaReg v j) x =
      Viscous.anchoredStream_smooth j (x + v) - Viscous.anchoredStream_smooth j v := by
  have hsum (a : OmegaReg d gamma) (y : Vec d) :=
    (Viscous.anchoredStream_smooth_tendstoLocallyUniformly hgamma a).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ y)
  refine tendsto_nhds_unique (hsum (translateOmegaReg v j) x)
    (((hsum j (x + v)).sub (hsum j v)).congr ?_)
  intro N
  change (∑ n ∈ Finset.range N, (j.1 ((n : ℤ) + 1) (x + v) - j.1 ((n : ℤ) + 1) 0)) -
      (∑ n ∈ Finset.range N, (j.1 ((n : ℤ) + 1) v - j.1 ((n : ℤ) + 1) 0)) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  change (j.1 ((n : ℤ) + 1) (x + v) - j.1 ((n : ℤ) + 1) 0) -
      (j.1 ((n : ℤ) + 1) v - j.1 ((n : ℤ) + 1) 0) =
    ShellField.translateSequence v j.1 ((n : ℤ) + 1) x -
      ShellField.translateSequence v j.1 ((n : ℤ) + 1) 0
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, zero_add]
  abel

/-- Translation subtracts the constant skew sum of the positive-shell increments. -/
theorem anchoredStream_translate_omegaReg (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (v : Vec d) :
    let c : Mat d := ∑' n : ℕ, (j.1 ((n : ℤ) + 1) v - j.1 ((n : ℤ) + 1) 0)
    matTranspose c = -c ∧ ∀ x : Vec d,
      anchoredStream hgamma (translateOmegaReg v j) x =
        anchoredStream hgamma j (x + v) - c := by
  refine ⟨Viscous.anchoredStream_smooth_skew hgamma j v, fun x => ?_⟩
  have hrough : Viscous.anchoredStream_rough (translateOmegaReg v j) x =
      Viscous.anchoredStream_rough j (x + v) := by
    apply tsum_congr
    intro n
    change ShellField.translateSequence v j.1 (-(n : ℤ)) x = _
    rw [ShellField.translateSequence_apply, ShellField.translate_apply]
  rw [Viscous.anchoredStream_eq_rough_add_smooth, Viscous.anchoredStream_eq_rough_add_smooth,
    hrough, smooth_translate hgamma]
  change _ + (_ - Viscous.anchoredStream_smooth j v) =
    _ + _ - Viscous.anchoredStream_smooth j v
  abel

private theorem cutoff_increment_tendsto (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) :
    Tendsto (fun L : ℤ => cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) x -
        cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) 0) atTop
      (𝓝 (anchoredStream hgamma j x - anchoredStream hgamma j 0)) := by
  have h := (recenteredCutoff_tendstoLocallyUniformly hgamma j).tendstoLocallyUniformlyOn
    (s := Set.univ)
  refine ((h.tendsto_at (Set.mem_univ x)).sub (h.tendsto_at (Set.mem_univ (0 : Vec d)))).congr ?_
  intro L
  abel

/-- Dilation subtracts a spatially constant skew matrix. Its value is
(3^{-gamma l}(kappa_0(j)(0)-kappa_l(j)(0))), including for negative (l). -/
theorem anchoredStream_dilate_omegaReg (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (l : ℤ) :
    let omega := cutoffSampleOfOmegaReg hgamma.1 j
    let a : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let c : Mat d := a • (cutoff 0 omega 0 - cutoff l omega 0)
    matTranspose c = -c ∧ ∀ x : Vec d,
      anchoredStream hgamma (dilateOmegaReg l j) x =
        a • anchoredStream hgamma j ((3 : ℝ) ^ l • x) - c := by
  dsimp only
  constructor
  · change ((3 : ℝ) ^ (-gamma * (l : ℝ)) • (_ - _ : Mat d)).transpose = _
    rw [Matrix.transpose_smul, Matrix.transpose_sub, cutoff_skew, cutoff_skew,
      neg_sub_neg, ← smul_neg, neg_sub]
  · intro x
    have hshift : Tendsto (fun L : ℤ => L + l) atTop atTop :=
      tendsto_atTop_add_const_right atTop l tendsto_id
    have h := ((cutoff_increment_tendsto hgamma j ((3 : ℝ) ^ l • x)).comp hshift).const_smul
      ((3 : ℝ) ^ (-gamma * (l : ℝ)))
    have he := tendsto_nhds_unique (cutoff_increment_tendsto hgamma (dilateOmegaReg l j) x)
      (h.congr fun L => by
        dsimp only [Function.comp_apply]
        rw [cutoff_dilate_omegaReg, cutoff_dilate_omegaReg, smul_zero, smul_sub])
    rw [anchoredStream_zero_eq_cutoff_zero hgamma (dilateOmegaReg l j),
      cutoff_dilate_omegaReg, smul_zero, anchoredStream_zero_eq_cutoff_zero, smul_sub] at he
    rw [sub_eq_iff_eq_add.mp he, smul_sub]
    abel

/-- The anchored stream is odd in the shell sequence. -/
theorem anchoredStream_negate_omegaReg (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) :
    anchoredStream hgamma (negateOmegaReg j) x = -anchoredStream hgamma j x := by
  rw [anchoredStream, anchoredStream]
  have hneg (n : ℤ) (y : Vec d) : (negateOmegaReg j).1 n y = -j.1 n y := by
    change ShellField.negateSequence j.1 n y = _
    rw [ShellField.negateSequence_apply, ShellField.negate_apply]
  have hstep (n : ℕ) :
      (negateOmegaReg j).1 ((n : ℤ) + 1) x - (negateOmegaReg j).1 ((n : ℤ) + 1) 0 =
        -(j.1 ((n : ℤ) + 1) x - j.1 ((n : ℤ) + 1) 0) := by
    simp only [hneg, neg_sub_neg, neg_sub]
  simp_rw [hstep, hneg, tsum_neg, neg_add]

end SpontaneousStochasticity.Gauge
