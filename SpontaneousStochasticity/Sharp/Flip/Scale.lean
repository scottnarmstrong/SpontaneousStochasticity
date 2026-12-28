module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Gauss.Variance
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Gauss.Parameters
import Mathlib.Data.Int.Log

/-! # Time and length at the triadic spreading scale -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Gauss Set Homogenization MeasureTheory MarkovProcess Viscous
open scoped NNReal

noncomputable section

/-- The normalized diffusive time and frequency satisfy the required compact bounds. -/
theorem normalized_scale {γ cstar : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar) (t : ℝ≥0) (ht : 0 < t) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m) :
    let T := Real.sqrt (cstar / γ) * t / Real.rpow 3 ((2 - γ) * m)
    let k := (3 : ℝ) ^ m / inviscidSpreadingLength hg hcstar t
    signalScale T k ∧ T * k ^ 2 = k ^ γ := by
  intro T k
  let D := Real.sqrt (cstar / γ)
  let R := inviscidSpreadingLength hg hcstar t
  let l := (3 : ℝ) ^ m
  have hR : 0 < R := gaussian_spreadingLength_pos hg hcstar ht
  have hl : 0 < l := zpow_pos (by norm_num) _
  have hk : 0 < k := div_pos hl hR
  have he : 0 < 2 - γ := by linarith [hg.2]
  have hRpow : R ^ (2 - γ) = D * t := by
    change ((D * (t : ℝ)) ^ (1 / (2 - γ))) ^ (2 - γ) = _
    rw [← Real.rpow_mul (by positivity : 0 ≤ D * (t : ℝ)),
      div_mul_cancel₀ _ he.ne', Real.rpow_one]
  have hlpow : l ^ (2 - γ) = Real.rpow 3 ((2 - γ) * m) := by
    dsimp [l]
    rw [← Real.rpow_intCast_mul (by norm_num), mul_comm]
  have hT : T = (R / l) ^ (2 - γ) := by
    rw [Real.div_rpow hR.le hl.le, hRpow, hlpow]
  have hk1 : k ≤ 1 := (div_le_one hR).2 hm.1
  have hk0 : 1 / 3 ≤ k := by
    apply (le_div_iff₀ hR).2
    have hu := hm.2
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hu
    change R < l * 3 at hu
    linarith
  have hTk : T * k ^ 2 = k ^ γ := by
    have hinv : R / l = k⁻¹ := by simp [k, l, R, inv_div]
    rw [hT, hinv, Real.inv_rpow hk.le, ← Real.rpow_natCast k 2,
      ← Real.rpow_neg hk.le, ← Real.rpow_add hk]
    congr 1
    push_cast
    ring
  obtain ⟨hlo, hhi⟩ := gaussian_spreading_time_bounds hg hcstar t m hm
  have hp : 0 < Real.rpow 3 ((2 - γ) * m) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨⟨⟨(le_div_iff₀ hp).2 (by simpa only [one_mul] using hhi),
    (div_le_iff₀ hp).2 (by linarith)⟩, ⟨hk0, hk1⟩, ?_⟩, hTk⟩
  rw [hTk]
  exact Real.rpow_le_one hk.le hk1 hg.1.le

/-- Every positive length lies between consecutive integer powers of three. -/
theorem logarithmic_cube (γ : ℝ) :
    ∃ m : ℤ, gaussianLogScale γ ≤ (3 : ℝ) ^ m ∧
      (3 : ℝ) ^ m < 3 * gaussianLogScale γ := by
  let L := gaussianLogScale γ
  have hL : 0 < L := gaussianLogScale_pos _
  let m := Int.log 3 L
  have hlo : (3 : ℝ) ^ m ≤ L := Int.zpow_log_le_self (by norm_num) hL
  have hhi : L < (3 : ℝ) ^ (m + 1) := Int.lt_zpow_succ_log_self (by norm_num) L
  by_cases he : L = (3 : ℝ) ^ m
  · exact ⟨m, he.le, by change (3 : ℝ) ^ m < 3 * L; rw [he]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m]⟩
  · refine ⟨m + 1, hhi.le, ?_⟩
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith [lt_of_le_of_ne hlo (Ne.symm he)]

/-- Viscosity in the new coordinates is still positive and at most one. -/
theorem normalized_viscosity {γ : ℝ} (m : ℤ) (ν : Set.Ioi (0 : ℝ))
    (hν : ν.1 ≤ Real.rpow 3 (γ * m)) :
    0 < Real.rpow 3 (-γ * m) * ν.1 ∧ Real.rpow 3 (-γ * m) * ν.1 ≤ 1 := by
  have hp : 0 < Real.rpow 3 (-γ * m) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨mul_pos hp ν.2, (mul_le_mul_of_nonneg_left hν hp.le).trans_eq ?_⟩
  change (3 : ℝ) ^ (-γ * (m : ℝ)) * (3 : ℝ) ^ (γ * (m : ℝ)) = 1
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  rw [show -γ * (m : ℝ) + γ * (m : ℝ) = 0 by ring, Real.rpow_zero]

/-- The probability law of the endpoint displacement in units of the given
inverse length, with arbitrary starting point. -/
@[expose] def displacementLaw {d : ℕ} (L : PathLaw d) (x : Vec d) (h : ℝ≥0)
    (k : ℝ) : ProbabilityMeasure (Vec d) :=
  L.map (fun w : ContinuousPath (Vec d) => k • (w h - x))

/-- Spatial translation changes the starting point to zero and shifts the sample. -/
theorem displacement_translate {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (x : Vec d) (h : ℝ≥0) (k : ℝ) :
    displacementLaw (livePathLawFor hd hg j ν x) x h k =
      displacementLaw (livePathLawFor hd hg (Gauge.translateOmegaReg x j) ν 0) 0 h k := by
  have hc := viscousPathLaw_translate hd hg j ν x 0
  rw [zero_add] at hc
  rw [← hc]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [displacementLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map]
  · congr 1
    funext w
    simp [Scale.affinePullbackPath]
  · exact (show Continuous (fun w : ContinuousPath (Vec d) => k • (w h - 0)) from
      ((ContinuousPath.continuous_eval h).sub continuous_const).const_smul k).measurable
  · exact (Scale.continuous_affinePullbackPath x 1 1).measurable

/-- At the spreading length the original normalized marginal is the endpoint
law in level-zero coordinates at the rescaled clock and frequency. -/
theorem displacement_dilate {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hcstar : 0 < cstar)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (m : ℤ)
    (t : ℝ≥0) (ht : 0 < t) :
    let k := (3 : ℝ) ^ m / inviscidSpreadingLength hg hcstar t
    let a := Real.rpow 3 ((2 - γ) * m)
    let ν' : Ioi (0 : ℝ) := ⟨Real.rpow 3 (-γ * m) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩
    rescaledTimeLaw hg hcstar t ht (livePathLawFor hd hg j ν 0) =
      displacementLaw (livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' 0) 0
        ((t : ℝ) / a).toNNReal k := by
  intro k a ν'
  let l := (3 : ℝ) ^ m
  have hl : 0 < l := zpow_pos (by norm_num) _
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hR : 0 < inviscidSpreadingLength hg hcstar t :=
    gaussian_spreadingLength_pos hg hcstar ht
  have hc := viscousPathLaw_dilate hd hg j ν m 0
  dsimp only at hc
  rw [smul_zero] at hc
  change (livePathLawFor hd hg j ν 0).map (Scale.affinePullbackPath 0 l a.toNNReal) =
    livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' 0 at hc
  rw [← hc]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [displacementLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map]
  · change (livePathLawFor hd hg j ν 0).toMeasure.map
      (fun w : ContinuousPath (Vec d) => (inviscidSpreadingLength hg hcstar t)⁻¹ • w t) = _
    congr 1
    funext w
    have hclock : a.toNNReal * ((t : ℝ) / a).toNNReal = t := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal a ha.le,
        Real.coe_toNNReal _ (div_nonneg (by positivity) ha.le)]
      field_simp
    change (inviscidSpreadingLength hg hcstar t)⁻¹ • w t =
      k • (l⁻¹ • (w (a.toNNReal * ((t : ℝ) / a).toNNReal) - 0) - 0)
    rw [hclock, sub_zero, sub_zero, smul_smul]
    have hk : k * l⁻¹ = (inviscidSpreadingLength hg hcstar t)⁻¹ := by
      change l / inviscidSpreadingLength hg hcstar t * l⁻¹ = _
      field_simp
    rw [hk]
  · exact (show Continuous (fun w : ContinuousPath (Vec d) =>
      k • (w ((t : ℝ) / a).toNNReal - 0)) from
      ((ContinuousPath.continuous_eval _).sub continuous_const).const_smul k).measurable
  · exact (Scale.continuous_affinePullbackPath 0 l a.toNNReal).measurable

end

end SpontaneousStochasticity.Sharp.Flip
