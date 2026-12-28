module

public import SpontaneousStochasticity.Composite.BlockInputMoments
public import SpontaneousStochasticity.Composite.BlockPointwise
public import SpontaneousStochasticity.Grad.MeanDefect
import SpontaneousStochasticity.Composite.BlockResponseMoments
import SpontaneousStochasticity.Composite.MomentPower
import SpontaneousStochasticity.Composite.BlockMomentOrders
import SpontaneousStochasticity.Composite.CutoffTileTransport
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Mean response of the neutral field at the base cutoff -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.BadEvents
open Homogenization Homogenization.Book Homogenization.Book.Ch02 Homogenization.Book.Ch04 MeasureTheory
open SpontaneousStochasticity.Blocks SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Grad
open scoped ENNReal

/-- On the cutoff sample law the literal neutral response is integrable.
Its integral is the expected response on the stationary coefficient law. -/
theorem composite_neutralBlock_response_integral {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (Q : TriadicCube d) (p q : Vec d) :
    let M := cutoffABKModel P hP ν
    let hκ := composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
    let μ := (Cutoff.cutoffSampleLaw M).toMeasure
    let J := fun ω : Cutoff.CutoffSample d =>
      responseJ (cubeDomain Q) ((composite_neutralBlockFamily ν m h h₀ ω.1).coeffOn Q) p q
    Integrable J μ ∧ (∫ ω, J ω ∂μ) = expectedResponseJCubeSet (shellSkewCoeffLaw P ν.1 hκ) Q p q := by
  intro M hκ μ J
  let f := fun j => skewRegCoeff ν.1 (shellSkewContinuous hκ.2.1 j)
  let F := restrictionResponseJObservableCubeSet Q p q
  let σ := shellSkewCoeffLaw P ν.1 hκ
  have hf : Measurable f := (measurable_skewRegCoeff ν.1).comp (measurable_shellSkewContinuous hκ)
  have hI : Integrable F σ :=
    (shellSkewCoeffLaw_carrier ν.1 ν.2 hκ).integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
      Q p q (integrable_shell_coarseBlocks hP hκ ν.1 ν.2 Q)
  have hval : MeasurePreserving (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ P.toMeasure :=
    ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  have hmap : Measure.map (f ∘ Subtype.val) μ = σ := by
    change _ = Measure.map f P.toMeasure
    rw [← Measure.map_map hf measurable_subtype_coe, hval.map_eq]
  have hmeas : Measurable (f ∘ (Subtype.val : Cutoff.CutoffSample d → ShellSequence d)) :=
    hf.comp measurable_subtype_coe
  have he : J = F ∘ (f ∘ Subtype.val) := by
    funext ω
    dsimp only [J, F, Function.comp_apply]
    rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
    change ResponseJ (openCubeSet Q) p q (f ω.1).toFun = ResponseJ (cubeSet Q) p q (f ω.1).toFun
    exact (responseJ_cubeSet_eq_openCubeSet_of_triadicCube Q p q (f ω.1).toFun).symm
  have hi : Integrable F (Measure.map (f ∘ Subtype.val) μ) := hmap.symm ▸ hI
  refine ⟨he.symm ▸ (integrable_map_measure hi.aestronglyMeasurable hmeas.aemeasurable).mp hi, ?_⟩
  rw [he]
  change (∫ ω, F ((f ∘ Subtype.val) ω) ∂μ) = ∫ a, F a ∂σ
  rw [← integral_map hmeas.aemeasurable hi.aestronglyMeasurable, hmap]

/-- The expected response of the neutral block at the base cutoff is
bounded by C c₁ √γ, uniformly in viscosity, cutoff and unit direction. -/
theorem composite_block_mean_tile {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
        (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ),
        0 < c₁ → c₁ ≤ 1 →
        let h := blockWidth c₁ γ
        ∀ (_hh : 4 ≤ h) (h₀ : ℤ) (_hh₀ : 1 ≤ h₀) (_hh₀₄ : 4 * h₀ ≤ h) (e : Vec d),
        vecNormSq e = 1 →
        let hκ := composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
        shellExpectedResponseAt (shellSkewCoeffLaw P ν.1 hκ) m
          (effectiveDiffusivity P hP m ν : ℝ) e ≤ C * c₁ * Real.sqrt γ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨gD, CD, hgD, hgD₃₂, hCD, hD⟩ := composite_block_gauge_moments d cstar hcstar
  obtain ⟨c, CL, gL, hc, hCL, hgL, _, hL⟩ := cutoff_tile_moments d cstar hcstar
  obtain ⟨CJ, hCJ, hJ⟩ := composite_block_base_response_bound hd
  let g := min gD gL
  let A := max (CD * Real.sqrt 8) (max (CL * (1 + 8 ^ (32 / 15 : ℝ))) (Real.sqrt CL))
  have hA : 0 ≤ A := (mul_nonneg hCD.le (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  let C := CJ * (A ^ 2 + 5 * (1 + 3 * A) ^ 8)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨g, C, lt_min hgD hgL, (min_le_left _ _).trans hgD₃₂, hC, ?_⟩
  intro γ hg hsmall P hP ν m c₁ _ hc₁ h hh h₀ hh₀ hh₀₄ e he hκ
  have hg₁ : γ ≤ 1 := (hsmall.trans ((min_le_left _ _).trans hgD₃₂)).trans (by norm_num)
  have hh₁ : 0 ≤ h₀ := by omega
  have hh₂ : h₀ < h := by omega
  have hhcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
  have hhfloor : (h : ℝ) ≤ c₁ / Real.sqrt γ := by
    rw [div_eq_mul_inv]
    exact Int.floor_le _
  have hcast : (h.toNat : ℝ) = (h : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hheight, hhinv, _⟩ := composite_block_height_bounds hg hg₁ hc₁ h.toNat (hcast.trans_le hhfloor)
  rw [hcast] at hheight hhinv
  let M := cutoffABKModel P hP ν
  let S := effectiveDiffusivity P hP m ν
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let W := originCube d m
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
  let B := fun ω : Cutoff.CutoffSample d =>
    ShellField.scale S.1⁻¹ (Provider.Stream.shellIncrement ω.1 (m + h₀) (m + h))
  let p := (Real.sqrt S.1)⁻¹ • e
  let q := Real.sqrt S.1 • e
  let J := fun ω : Cutoff.CutoffSample d =>
    responseJ (cubeDomain W) ((composite_neutralBlockFamily ν m h h₀ ω.1).coeffOn W) p q
  let D := fun ω => blockDerivativeSize W.scale (cubeBasePoint W) (B ω)
  let L := fun ω => S.1 * (lambdaSq W (1 / 512) (.finite 2) (a ω))⁻¹
  let K := fun ω => skewSupNorm (openCubeSet W) (B ω)
  let X := fun ω => (HomogenizationErrorOnCube W (1 / 512) .infinity (.finite 2) (a ω) (scalarMatrix S.1)) ^ 2
  obtain ⟨hi, hI⟩ := composite_neutralBlock_response_integral hP ν m h h₀ hh₁ hh₂.le W p q
  have hval : MeasurePreserving (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ P.toMeasure :=
    ⟨measurable_subtype_coe, Cutoff.map_cutoffSampleLaw_val M⟩
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
    (Model.omegaReg_measure_eq_one P hP)
  have he' : vecNorm e = 1 := by
    apply le_antisymm
    · exact le_of_sq_le_sq (by rw [vecNorm_sq_eq_vecNormSq, he, one_pow]) zero_le_one
    · exact le_of_sq_le_sq (by rw [vecNorm_sq_eq_vecNormSq, he, one_pow]) (vecNorm_nonneg _)
  have hpt : ∀ᵐ ω ∂μ, J ω ≤ CJ * ((1 + D ω * L ω) * (X ω + L ω * K ω ^ 2) + D ω ^ 2 * (1 + L ω ^ 2)) := by
    filter_upwards [hval.quasiMeasurePreserving.ae hreg] with ω hw
    let j : OmegaReg d γ := ⟨ω.1, hw⟩
    have hex : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
    have h := hJ M hg m h h₀ hh₁ hh₂.le W j e he'
    simp only [hex] at h
    exact h
  obtain ⟨hDer, hVal⟩ := hD γ hg (hsmall.trans (min_le_left _ _)) P hP ν m h h₀ hh₁ hh₂
    hhinv W rfl 8 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hDer hVal
  obtain ⟨hLow, _, hX⟩ := hL γ hg (hsmall.trans (min_le_right _ _)) P hP m ν (triadicCubeShift W) 8 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hLow
  have hX' : eLpNorm X 2 μ ≤ ENNReal.ofReal (A * γ) := by
    have he := (cutoff_tile_defect_ae_eq M W ⟨1 / 512, by norm_num⟩).pow_const (2 : ℕ)
    change X =ᵐ[μ] _ at he
    have hA' : Real.sqrt CL ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have hB : 0 ≤ Real.sqrt CL * γ := by positivity
    have hX₁ : (eLpNorm X 2 μ) ^ (2 : ℕ) ≤ ENNReal.ofReal (Real.sqrt CL * γ) ^ (2 : ℕ) := by
      rw [eLpNorm_congr_ae he, ← ENNReal.ofReal_pow hB, mul_pow, Real.sq_sqrt hCL.le]
      exact hX
    have hX₂ := composite_enorm_le_of_sq_le hX₁
    exact hX₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA' hg.le))
  have hD' : eLpNorm D 8 μ ≤ ENNReal.ofReal (A * Real.sqrt γ) := by
    refine hDer.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (3 : ℝ) ^ (-h₀) ≤ 1 := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast neg_nonpos.mpr hh₁)
    calc
      _ ≤ CD * Real.sqrt (8 * γ) := mul_le_of_le_one_right (by positivity) hpow
      _ = CD * Real.sqrt 8 * Real.sqrt γ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hL' : eLpNorm L 8 μ ≤ ENNReal.ofReal A := by
    have hEq (ω : Cutoff.CutoffSample d) := (composite_cutoff_tile_ellipticity_eq M W ω).1
    rw [show W.scale = m from rfl] at hEq
    simp_rw [L, a, hEq]
    refine hLow.trans (ENNReal.ofReal_le_ofReal ?_)
    have hExp : Real.exp (-c / γ) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hg.le)
    have hBound : CL * (1 + 8 ^ (32 / 15 : ℝ)) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left (by positivity) hExp) 1) hCL.le |>.trans_eq (by ring)).trans hBound
  have hK' : eLpNorm K 8 μ ≤ ENNReal.ofReal (A * Real.sqrt (γ * ((h : ℝ) - (h₀ : ℝ)))) := by
    refine hVal.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : 8 * γ * ((h : ℝ) - (h₀ : ℝ)) = 8 * (γ * ((h : ℝ) - (h₀ : ℝ))) := by ring
    rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hL₀ (ω : Cutoff.CutoffSample d) : 0 ≤ L ω :=
    mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg W (a ω) (by norm_num) (by norm_num)))
  have hK₀ (ω : Cutoff.CutoffSample d) : 0 ≤ K ω := by
    unfold K skewSupNorm
    exact Real.iSup_nonneg fun x => matrixOperatorNorm_nonneg _
  have hℓ : 0 < (h : ℝ) - (h₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hh₂)
  have hmean := composite_block_response_mean_from_moments hg hg₁ hℓ hCJ.le hA
    (fun ω => sq_nonneg _) (fun ω => composite_blockDerivativeSize_nonneg W (B ω)) hL₀ hK₀
    hi hpt hX' hD' hL' hK'
  have hg' : γ ≤ c₁ * Real.sqrt γ :=
    (le_mul_of_one_le_right hg.le (by exact_mod_cast (show (1 : ℤ) ≤ h by omega))).trans hheight
  have hh' : γ * ((h : ℝ) - (h₀ : ℝ)) ≤ c₁ * Real.sqrt γ :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by exact_mod_cast hh₁)) hg.le).trans hheight
  change (∫ ω, J ω ∂μ) = expectedResponseJCubeSet (shellSkewCoeffLaw P ν.1 hκ) W p q at hI
  change expectedResponseJCubeSet (shellSkewCoeffLaw P ν.1 hκ) W p q ≤ C * c₁ * Real.sqrt γ
  rw [← hI]
  refine hmean.trans ?_
  calc
    _ ≤ CJ * ((c₁ * Real.sqrt γ) * A ^ 2 + (5 * (c₁ * Real.sqrt γ)) * (1 + 3 * A) ^ 8) := by
      apply mul_le_mul_of_nonneg_left _ hCJ.le
      exact add_le_add (mul_le_mul_of_nonneg_right hg' (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith only [hg', hh']) (by positivity))
    _ = _ := by dsimp only [C]; ring

end SpontaneousStochasticity.Composite
