module

public import SpontaneousStochasticity.Composite.BlockInputMoments
public import SpontaneousStochasticity.Composite.BlockMajorantMoments
import SpontaneousStochasticity.Composite.BlockMomentOrders

/-! # The polynomial majorant moment on one base tile -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- For the logarithmically increased moment order, each of the four
input moments retains the scale and the powers stated in the paper. -/
theorem composite_block_tile_input_moments {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ)
        (h : ℕ), 1 ≤ h → (h : ℝ) * Real.sqrt γ ≤ 1 →
        ∀ (h₀ : ℤ), 0 ≤ h₀ → h₀ < (h : ℤ) →
        ∀ (p q : ℝ), 1 ≤ p → 1 ≤ q → q ≤ 12 * (p + (d : ℝ) * (h : ℝ) * Real.log 3) →
        ∀ (W : TriadicCube d), W.scale = m →
          let M := cutoffABKModel P hP ν
          let S := Annealed.sigmaBar M m
          let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
          let B := fun ω : Cutoff.CutoffSample d =>
            ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + (h : ℤ)))
          let μ := (Cutoff.cutoffSampleLaw M).toMeasure
          eLpNorm (fun ω => blockDerivativeSize W.scale (cubeBasePoint W) (B ω))
              (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * p ^ (1 / 2 : ℝ)) ∧
          eLpNorm (fun ω => S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹)
              (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * p ^ (32 / 15 : ℝ)) ∧
          eLpNorm (fun ω => S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω))
              (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * p ^ (16 / 5 : ℝ)) ∧
          eLpNorm (fun ω => skewSupNorm (openCubeSet W) (B ω))
              (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (q * γ * (h : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨gD, CD, hgD, hgD₃₂, hCD, hD⟩ := composite_block_gauge_moments d cstar hcstar
  obtain ⟨c, CL, gL, hc, hCL, hgL, _, hL⟩ := cutoff_tile_moments d cstar hcstar
  obtain ⟨F, hF, hord⟩ := composite_block_moment_order_bounds d hc

  let A := max CD (max (CD * Real.sqrt F) (CL * (1 + 2 * F)))
  have hA : 0 < A := hCD.trans_le (le_max_left _ _)
  let g := min gD gL
  refine ⟨g, A, lt_min hgD hgL, (min_le_left _ _).trans hgD₃₂, hA, ?_⟩
  intro γ hg hsmall P hP ν m h hh hhs h₀ hh₀ hh₁ p q hp hq hq' W hW M S a B μ
  have hg₁ : γ ≤ 1 := (hsmall.trans ((min_le_left _ _).trans hgD₃₂)).trans (by norm_num)
  obtain ⟨_, hqg, hexp⟩ := hord hg hg₁ hp (zero_le_one.trans hq) h hh hhs hq'
  have hhinv : (h : ℝ) ≤ γ⁻¹ := by
    have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hg)).mpr hhs
    exact (composite_block_height_bounds hg hg₁ le_rfl h hh).2.1
  obtain ⟨hDer, hVal⟩ := hD γ hg (hsmall.trans (min_le_left _ _)) P hP ν m (h : ℤ) h₀ hh₀ hh₁
    (by simpa only [Int.cast_natCast] using hhinv) W hW q hq
  obtain ⟨hLow, hUp, _⟩ := hL γ hg (hsmall.trans (min_le_right _ _)) P hP m ν (triadicCubeShift W) q hq
  let L := fun ω => S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹
  let U := fun ω => S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω)
  have hLaw (ω : Cutoff.CutoffSample d) := composite_cutoff_tile_ellipticity_eq M W ω
  simp only [hW] at hLaw
  have hLc : L = (fun ω => (effectiveDiffusivity P hP m ν : ℝ) *
      Observable.cutoffLowerEllipticityInv M m m (1 / 512) (by norm_num) (.finite ⟨2, by norm_num⟩)
        (Cutoff.translateCutoffSample (triadicCubeShift W) ω)) := by
    funext ω
    exact congrArg (fun x => S.1 * x) (hLaw ω).1
  have hUc : U = (fun ω => (effectiveDiffusivity P hP m ν : ℝ)⁻¹ *
      Observable.cutoffUpperEllipticity M m m (1 / 512) (by norm_num) (.finite ⟨2, by norm_num⟩)
        (Cutoff.translateCutoffSample (triadicCubeShift W) ω)) := by
    funext ω
    exact congrArg (fun x => S.1⁻¹ * x) (hLaw ω).2
  have hsqrt : Real.sqrt (F * p) = Real.sqrt F * p ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (zero_le_one.trans hF), Real.sqrt_eq_rpow p]
  have hAD : CD * Real.sqrt F ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAL : CL * (1 + 2 * F) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hDer.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (3 : ℝ) ^ (-h₀) ≤ 1 := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast neg_nonpos.mpr hh₀)
    calc
      _ ≤ CD * Real.sqrt (q * γ) := mul_le_of_le_one_right (by positivity) hpow
      _ ≤ CD * Real.sqrt (F * p) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqg) hCD.le
      _ ≤ A * p ^ (1 / 2 : ℝ) := by
        rw [hsqrt, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hAD (Real.rpow_nonneg (zero_le_one.trans hp) _)
  · change eLpNorm L _ _ ≤ _
    rw [hLc]
    refine hLow.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp₁ : 1 ≤ p ^ (32 / 15 : ℝ) := Real.one_le_rpow hp (by norm_num)
    have he := hexp (32 / 15) (by norm_num) (by norm_num)
    calc
      _ ≤ CL * ((1 + 2 * F) * p ^ (32 / 15 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hCL.le
        nlinarith only [hp₁, he, show 0 ≤ F * p ^ (32 / 15 : ℝ) by positivity]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hAL (Real.rpow_nonneg (zero_le_one.trans hp) _)
  · change eLpNorm U _ _ ≤ _
    rw [hUc]
    refine hUp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp₁ : 1 ≤ p ^ (16 / 5 : ℝ) := Real.one_le_rpow hp (by norm_num)
    have hp₂ : p ≤ p ^ (16 / 5 : ℝ) :=
      (Real.rpow_one p).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
    have he := hexp (16 / 5) (by norm_num) (by norm_num)
    have hq₃ := hqg.trans (mul_le_mul_of_nonneg_left hp₂ (zero_le_one.trans hF))
    calc
      _ ≤ CL * ((1 + 2 * F) * p ^ (16 / 5 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hCL.le
        linarith only [hp₁, he, hq₃]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hAL (Real.rpow_nonneg (zero_le_one.trans hp) _)
  · refine hVal.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh' : (0 : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hh₀
    simp only [Int.cast_natCast]
    exact mul_le_mul (le_max_left _ _)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self _ hh') (by positivity)))
      (Real.sqrt_nonneg _) hA.le

/-- Each base-tile majorant has the prescribed size even at the moment
order needed to take a maximum over the whole block. -/
theorem composite_block_tile_majorant_moment {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ)
        (h : ℕ), 1 ≤ h → (h : ℝ) * Real.sqrt γ ≤ 1 →
        ∀ (h₀ : ℤ), 0 ≤ h₀ → h₀ < (h : ℤ) →
        ∀ (p r : ℝ), 1 ≤ p → 1 ≤ r → r ≤ 3 * (p + (d : ℝ) * (h : ℝ) * Real.log 3) →
        ∀ (W : TriadicCube d), W.scale = m →
          let M := cutoffABKModel P hP ν
          let S := Annealed.sigmaBar M m
          let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
          let B := fun ω : Cutoff.CutoffSample d =>
            ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + (h : ℤ)))
          eLpNorm (fun ω => blockDefectMajorant
            (blockDerivativeSize W.scale (cubeBasePoint W) (B ω))
            (S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹)
            (S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω))
            (skewSupNorm (openCubeSet W) (B ω))) (ENNReal.ofReal r) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * p ^ 4) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, C, hg, hg₃₂, hC, hinput⟩ := composite_block_tile_input_moments hd cstar hcstar
  obtain ⟨F, hF, hord⟩ := composite_block_moment_order_bounds d (c := 1) zero_lt_one
  let A := max C (C * Real.sqrt F)
  have hA : 0 ≤ A := hC.le.trans (le_max_left _ _)
  refine ⟨g, 14 * (1 + 4 * A) ^ 4, hg, hg₃₂, by positivity, ?_⟩
  intro γ hg' hsmall P hP ν m h hh hhs h₀ hh₀ hh₁ p r hp hr hr' W hW M S a B
  let q := 4 * r
  have hq : 1 ≤ q := by dsimp only [q]; linarith only [hr]
  have hq' : q ≤ 12 * (p + (d : ℝ) * (h : ℝ) * Real.log 3) := by
    dsimp only [q]
    linarith only [hr']
  have hg₁ : γ ≤ 1 := (hsmall.trans hg₃₂).trans (by norm_num)
  have hqgh := (hord hg' hg₁ hp (zero_le_one.trans hq) h hh hhs hq').1
  obtain ⟨hDer, hLow, hUp, hVal⟩ :=
    hinput γ hg' hsmall P hP ν m h hh hhs h₀ hh₀ hh₁ p q hp hq hq' W hW
  let D := fun ω => blockDerivativeSize W.scale (cubeBasePoint W) (B ω)
  let L := fun ω => S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹
  let U := fun ω => S.1⁻¹ * LambdaSq W (1 / 512) (.finite 2) (a ω)
  let V := fun ω => skewSupNorm (openCubeSet W) (B ω)
  have hL₀ (ω : Cutoff.CutoffSample d) : 0 ≤ L ω :=
    mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg W (a ω) (by norm_num) (by norm_num)))
  have hU₀ (ω : Cutoff.CutoffSample d) : 0 ≤ U ω :=
    mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg W (a ω) (by norm_num) (by norm_num))
  have hV₀ (ω : Cutoff.CutoffSample d) : 0 ≤ V ω := by
    unfold V skewSupNorm
    exact Real.iSup_nonneg fun x => matrixOperatorNorm_nonneg _
  have hsqrt : Real.sqrt (F * p) = Real.sqrt F * p ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (zero_le_one.trans hF), Real.sqrt_eq_rpow p]
  refine composite_block_majorant_eLpNorm (H := D) (Lminus := L) (Lplus := U) (K := V)
    (fun ω => composite_blockDerivativeSize_nonneg W (B ω)) hL₀ hU₀ hV₀ hr hp hA ?_ ?_ ?_ ?_
  · exact hDer.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (zero_le_one.trans hp) _)))
  · exact hLow.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (Real.rpow_nonneg (zero_le_one.trans hp) _) hA))
  · exact hUp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (Real.rpow_nonneg (zero_le_one.trans hp) _) hA))
  · refine hVal.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * Real.sqrt (F * p) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqgh) hC.le
      _ ≤ _ := by
        rw [hsqrt, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans hp) _)

end SpontaneousStochasticity.Composite
