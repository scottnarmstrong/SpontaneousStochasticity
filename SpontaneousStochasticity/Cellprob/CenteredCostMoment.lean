module

public import SpontaneousStochasticity.Cellprob.CenteredCostBound
public import SpontaneousStochasticity.Cellprob.CutoffDefectMoment
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Cellprob.MomentAlgebra
import SpontaneousStochasticity.ABKHomogenization.UpperShellMoments
import SpontaneousStochasticity.ABKHomogenization.Size
import Algsuperdiff.Section3.Observable.CutoffHomogenizationError

/-! # Viscosity-uniform moments of the centered pure-current cost -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open SpontaneousStochasticity.ABKHomogenization CoarseObservables
open scoped ENNReal

private theorem centeredCost_majorant {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (A : ABKModel d) (j : OmegaReg d gamma) (m : ℤ)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hsize : D * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ (Annealed.sigmaBar A m : ℝ))
    (hbound : let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
      let a := Cellpair.anchoredCellCoeff hg j (cubeDomain (originCube d m)) ⟨A.nu, A.nu_pos⟩ false
      let Y := Book.Ch02.HomogenizationErrorOnCube (originCube d m) (1 / 4) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily A m omega)
        (isotropicComparatorMatrix (Annealed.sigmaBar A m))
      (Annealed.sigmaBar A m : ℝ) *
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain (originCube d m)) a) ≤
          C * (1 + (cellUpperShellBudget j m (0 : Vec d)).toReal / (Annealed.sigmaBar A m : ℝ)) *
            (1 + Y) ^ (4 : ℕ)) :
    let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
    let a := Cellpair.anchoredCellCoeff hg j (cubeDomain (originCube d m)) ⟨A.nu, A.nu_pos⟩ false
    let Y := Book.Ch02.HomogenizationErrorOnCube (originCube d m) (1 / 4) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily A m omega)
      (isotropicComparatorMatrix (Annealed.sigmaBar A m))
    ENNReal.ofReal ((3 : ℝ) ^ (gamma * (m : ℝ)) *
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain (originCube d m)) a)) ≤
      ENNReal.ofReal (C / D) *
        ((1 + upperShellSize j m 0 * ENNReal.ofReal (Annealed.sigmaBar A m : ℝ)⁻¹) *
          (1 + ENNReal.ofReal Y) ^ (4 : ℕ)) := by
  intro omega a Y
  let sigma := (Annealed.sigmaBar A m : ℝ)
  let c := matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain (originCube d m)) a)
  let B := cellUpperShellBudget j m (0 : Vec d)
  let r := (3 : ℝ) ^ (gamma * (m : ℝ))
  have hs : 0 < sigma := (Annealed.sigmaBar A m).2
  have hc : 0 ≤ c := norm_nonneg _
  have hy : 0 ≤ Y := by
    change 0 ≤ Real.rpow _ (1 / 2)
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_nonneg _
  have hD' : r ≤ D⁻¹ * sigma := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hD).2 ((mul_comm _ _).trans_le hsize)
  have h := calc
    r * c ≤ D⁻¹ * (sigma * c) :=
      (mul_le_mul_of_nonneg_right hD' hc).trans_eq (mul_assoc _ _ _)
    _ ≤ D⁻¹ * (C * (1 + B.toReal / sigma) * (1 + Y) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hD.le)
    _ = (C / D) * ((1 + B.toReal / sigma) * (1 + Y) ^ (4 : ℕ)) := by ring
  change ENNReal.ofReal (r * c) ≤ _
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  have hB : ENNReal.ofReal (B.toReal / sigma) ≤
      upperShellSize j m 0 * ENNReal.ofReal sigma⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr hs.le)]
    exact mul_le_mul_left ((ENNReal.ofReal_toReal_le).trans
      (cellUpperShellBudget_le_upperShellSize (hg.2.trans_lt (by norm_num)) j m 0)) _
  rw [ENNReal.ofReal_mul (div_nonneg hC.le hD.le), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hy,
    ENNReal.ofReal_add zero_le_one (div_nonneg ENNReal.toReal_nonneg hs.le), ENNReal.ofReal_one]
  exact mul_le_mul_right (mul_le_mul_left (add_le_add le_rfl hB) _) _

/-- All finite moments of the scale-weighted cost on the centered cube,
uniformly for `m ∈ ℤ` and every positive viscosity. -/
theorem centeredCellCost_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hsmall : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hg0 : gamma ≤ gamma0)
        (p : ℝ), 1 ≤ p → ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P)
            (m : ℤ) (nu : {v : ℝ // 0 < v}),
            let U := cubeDomain (originCube d m)
            (∫⁻ j : OmegaReg d gamma, ENNReal.ofReal ((3 : ℝ) ^ (gamma * (m : ℝ)) *
              matrixNorm (Book.Ch02.sigmaStarInvCoarse U
                (Cellpair.anchoredCellCoeff ⟨hg, hg0.trans hsmall⟩ j U nu false))) ^ p
                  ∂Measure.comap Subtype.val P.toMeasure) ≤ C := by
  obtain ⟨g₁, C₁, hg₁, hg₁', hC₁, hB⟩ := upperShellSize_normalized_moment d cstar hcstar
  obtain ⟨g₂, hg₂, _, hY⟩ := cellprob_cutoffDefect_moment d cstar hcstar
  obtain ⟨g₃, hg₃, _, hsize⟩ := effectiveDiffusivity_size d cstar hcstar
  obtain ⟨C, hC, hbound⟩ := centeredCellCost_mul_sigma_le d hd
  refine ⟨min g₁ (min g₂ g₃), lt_min hg₁ (lt_min hg₂ hg₃), (min_le_left _ _).trans hg₁', ?_⟩
  intro gamma hg hgamma p hp
  have hg1 := hgamma.trans (min_le_left _ _)
  have hg2 := hgamma.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 := hgamma.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 := zero_lt_one.trans_le hp
  have hp2 : 1 ≤ 2 * p := by linarith only [hp]
  have hp8 : 1 ≤ 8 * p := by linarith only [hp]
  obtain ⟨J, _, hJ⟩ := hY (8 * p) hp8
  let D := 1 / 2 * Real.sqrt (cstar / gamma)
  have hD : 0 < D := by dsimp [D]; positivity
  let CB : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (2 * p) *
    (1 + ENNReal.ofReal (C₁ * Real.sqrt ((2 * p) * gamma)) ^ (2 * p))
  let CY : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (8 * p) * (1 + ENNReal.ofReal J ^ (8 * p))
  let Ctot : ℝ≥0∞ := ENNReal.ofReal (C / D) ^ p * (CB ^ (1 / 2 : ℝ) * CY ^ (1 / 2 : ℝ))
  refine ⟨Ctot, ?_, ?_⟩
  · have hb : CB ≠ ⊤ := by dsimp only [CB]; finiteness
    have hy : CY ≠ ⊤ := by dsimp only [CY]; finiteness
    apply lt_top_iff_ne_top.mpr
    dsimp only [Ctot]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hy))
  intro P hP m nu U
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  let : IsProbabilityMeasure mu := cellprob_isProbabilityMeasure_regular P hP
  let A := cutoffABKModel P hP nu
  let sigma := (Annealed.sigmaBar A m : ℝ)
  let g := Gauge.cutoffSampleOfOmegaReg (d := d) hg
  let Y (j : OmegaReg d gamma) := Book.Ch02.HomogenizationErrorOnCube (originCube d m)
    (1 / 4) .infinity (.finite 2) (coefficientCutoffTriadicCoeffFamily A m (g j))
    (isotropicComparatorMatrix (Annealed.sigmaBar A m))
  let B (j : OmegaReg d gamma) := upperShellSize j m 0 * ENNReal.ofReal sigma⁻¹
  let X (j : OmegaReg d gamma) := 1 + B j
  let Z (j : OmegaReg d gamma) := 1 + ENNReal.ofReal (Y j)
  let hgamma' : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg, hg1.trans hg₁'⟩
  have hs : D * (3 : ℝ) ^ (gamma * (m : ℝ)) ≤ sigma :=
    (hsize gamma hg hg3 P hP m nu).2.2.1
  have hm := cellprob_cutoffSample_measurePreserving hg P hP nu
  let s : {t : ℝ // 0 < t} := ⟨1 / 4, by norm_num⟩
  have he := hm.quasiMeasurePreserving.ae_eq_comp
    (cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube A m s)
  have hmY : AEMeasurable Y mu :=
    ((measurable_cutoffHomogenizationError A m s).comp hm.measurable).aemeasurable.congr he
  have hmB : Measurable B :=
    (upperShellSize_measurable (hgamma'.2.trans_lt (by norm_num)) m 0).mul_const _
  have hmX : AEMeasurable X mu := (measurable_const.add hmB).aemeasurable
  have hmZ : AEMeasurable Z mu := aemeasurable_const.add (ENNReal.measurable_ofReal.comp_aemeasurable hmY)
  have hBr := hB gamma hg hg1 P hP m 0 nu (2 * p) hp2
  have hb : (∫⁻ j, B j ^ (2 * p) ∂mu) ≤ ENNReal.ofReal (C₁ * Real.sqrt ((2 * p) * gamma)) ^ (2 * p) := by
    have he := ENNReal.rpow_le_rpow hBr (zero_lt_one.trans_le hp2).le
    rw [ENNReal.rpow_inv_rpow (zero_lt_one.trans_le hp2).ne'] at he
    exact he
  have hX : (∫⁻ j, X j ^ (2 * p) ∂mu) ≤ CB := by
    refine (cellprob_lintegral_add_rpow_le aemeasurable_const hmB.aemeasurable
      (zero_lt_one.trans_le hp2).le).trans ?_
    rw [ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
    exact mul_le_mul_right (add_le_add le_rfl hb) _
  have hy := hJ gamma hg hg2 P hP nu m
  have hZ : (∫⁻ j, Z j ^ (8 * p) ∂mu) ≤ CY := by
    refine (cellprob_lintegral_add_rpow_le aemeasurable_const
      (ENNReal.measurable_ofReal.comp_aemeasurable hmY) (zero_lt_one.trans_le hp8).le).trans ?_
    rw [ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
    exact mul_le_mul_right (add_le_add le_rfl hy) _
  have hpwise (j : OmegaReg d gamma) :
      ENNReal.ofReal ((3 : ℝ) ^ (gamma * (m : ℝ)) *
        matrixNorm (Book.Ch02.sigmaStarInvCoarse U
          (Cellpair.anchoredCellCoeff hgamma' j U nu false))) ≤
        ENNReal.ofReal (C / D) * (X j * Z j ^ (4 : ℕ)) :=
    centeredCost_majorant hgamma' A j m hC hD hs (hbound hgamma' A j m)
  refine (lintegral_mono (fun j => ENNReal.rpow_le_rpow (hpwise j) hp0.le)).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ (_ * _) hp0.le]
  have hmXZ : AEMeasurable (fun j => (X j * Z j ^ (4 : ℕ)) ^ p) mu :=
    (hmX.mul (hmZ.pow_const (4 : ℕ))).pow_const p
  rw [lintegral_const_mul'' _ hmXZ]
  have hCS := cellprob_lintegral_mul_rpow_le hmX (hmZ.pow_const (4 : ℕ)) hp0.le
  change (∫⁻ j, (X j * Z j ^ (4 : ℕ)) ^ p ∂mu) ≤
    (∫⁻ j, X j ^ (2 * p) ∂mu) ^ (1 / 2 : ℝ) *
      (∫⁻ j, (Z j ^ (4 : ℕ)) ^ (2 * p) ∂mu) ^ (1 / 2 : ℝ) at hCS
  have he (j : OmegaReg d gamma) : (Z j ^ (4 : ℕ)) ^ (2 * p) = Z j ^ (8 * p) := by
    rw [← ENNReal.rpow_natCast_mul]
    push_cast
    ring_nf
  simp_rw [he] at hCS
  exact mul_le_mul_right (hCS.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hX (by norm_num)) (ENNReal.rpow_le_rpow hZ (by norm_num)))) _

end SpontaneousStochasticity.Cellprob
