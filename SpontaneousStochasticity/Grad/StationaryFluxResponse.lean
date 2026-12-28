module

public import SpontaneousStochasticity.Grad.AffineRealization
public import SpontaneousStochasticity.Grad.LocalLinearResponse
import SpontaneousStochasticity.Grad.StationaryVolumeAverage
import SpontaneousStochasticity.Grad.ResponseExpectationBound
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import SpontaneousStochasticity.Cellpair.Projection

/-! # The expected linear response for stationary gradients -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book.Ch04 Algsuperdiff.Frozen.Assumptions MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary flux at the sample origin, integrated against its law. -/
@[expose] noncomputable def shellStationaryMeanFlux (P : ProbabilityMeasure (ShellSequence d))
    (ν : ℝ) (κ : ShellSequence d → Vec d → Mat d) (e : Vec d) (F : ShellGradientL2 P) :
    HilbertVec d :=
  ∫ ω, shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω) ω ∂P.toMeasure

private theorem gradient_linearResponse_ae (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (M : ℕ+) (p q : Vec d) :
    let Q := originCube d (M : ℕ)
    let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    let l (ω : ShellSequence d) := ⟪HilbertVec.ofVec p, shellSkewFlux ν κ G ω⟫_ℝ -
      ⟪HilbertVec.ofVec q, G ω⟫_ℝ
    let E (ω : ShellSequence d) := ν * ‖G ω‖ ^ 2
    ∀ᵐ ω ∂P.toMeasure,
      |volumeAverage (openCubeSet Q) (shellRealization l ω)| ≤
        Real.sqrt (volumeAverage (openCubeSet Q) (shellRealization E ω)) *
        Real.sqrt (2 * restrictionResponseJObservableCubeSet Q p q
          (skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω))) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let Q := originCube d (M : ℕ)
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  filter_upwards [ae_stationary_gradient_harmonic hP hκ ν e F hF] with ω hω
  obtain ⟨u, hu⟩ := hω
  let g (x : Vec d) := e + (shellRealization F ω x).toVec
  let k := shellSkewContinuous hκ.2.1 ω
  have hg := (hu M).2.2.2
  rw [Cellpair.triadicCube_eq_cellpair_openCubeSet] at hg
  have h := skewCoeff_local_linear_response ν hν k (hκ.2.2.1 ω) Q g hg p q
  have hφ (x : Vec d) : (shellRealization (shellSkewFlux ν κ G) ω x).toVec =
      matVecMul (ν • (1 : Mat d) + κ ω x) (g x) := by
    change (shellSkewFlux ν κ G (ShellField.translateSequence x ω)).toVec = _
    rw [shellSkewFlux_toVec]
    have hshift : κ (ShellField.translateSequence x ω) 0 = κ ω x := by
      simpa only [zero_add] using hκ.2.2.2.1 x ω (0 : Vec d)
    rw [hshift]
    rfl
  change _ ≤ _ at h ⊢
  convert h using 3
  · funext x
    change ⟪HilbertVec.ofVec p, shellRealization (shellSkewFlux ν κ G) ω x⟫_ℝ -
      ⟪HilbertVec.ofVec q, shellRealization G ω x⟫_ℝ = _
    simp only [HilbertVec.inner_def, HilbertVec.toVec_ofVec, hφ]
    rfl
  · congr 1
    funext x
    change ν * ‖shellRealization G ω x‖ ^ 2 = ν * vecNormSq (g x)
    rw [HilbertVec.norm_sq_eq_sum_sq]
    simp only [vecNormSq, vecDot, pow_two]
    rfl

/-- The expected linear response inequality in Section 4, valid for
each positive integer triadic scale and both arbitrary loadings. -/
theorem shell_stationary_gradient_linear_bound (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (M : ℕ+) (p q : Vec d) :
    let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    let μ := shellSkewCoeffLaw P ν hκ
    |⟪HilbertVec.ofVec p, shellStationaryMeanFlux P ν κ e F⟫_ℝ - vecDot q e| ≤
      Real.sqrt (ν * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure)) *
        Real.sqrt (2 * expectedResponseJCubeSet μ (originCube d (M : ℕ)) p q) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let Q := originCube d (M : ℕ)
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let Φ := shellSkewFlux ν κ G
  let l (ω : ShellSequence d) := ⟪HilbertVec.ofVec p, Φ ω⟫_ℝ - ⟪HilbertVec.ofVec q, G ω⟫_ℝ
  let E (ω : ShellSequence d) := ν * ‖G ω‖ ^ 2
  let a (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let μ := shellSkewCoeffLaw P ν hκ
  let r := restrictionResponseJObservableCubeSet Q p q
  have ha : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have hG₂ : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hG₁ := hG₂.integrable (by norm_num)
  have hΦ : Integrable Φ P.toMeasure := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      memLp_shellSkewFlux hκ ν hG₂ (q := 1) le_rfl one_lt_two
  have hl : Integrable l P.toMeasure :=
    (hΦ.const_inner _).sub (hG₁.const_inner _)
  have hE : Integrable E P.toMeasure :=
    ((memLp_two_iff_integrable_sq_norm hG₂.aestronglyMeasurable).1 hG₂).const_mul ν
  have hR : Integrable r μ :=
    (shellSkewCoeffLaw_carrier ν hν hκ).integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
      Q p q (integrable_shell_coarseBlocks hP hκ ν hν Q)
  have hR' : Integrable (fun ω => r (a ω)) P.toMeasure :=
    (integrable_map_measure hR.aestronglyMeasurable ha.aemeasurable).1 hR
  have hres := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (shell_integrable_volumeAverage hP hl Q) (shell_integrable_volumeAverage hP hE Q) (hR'.const_mul 2)
    (Eventually.of_forall fun ω => mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg (fun _ => mul_nonneg hν.le (sq_nonneg _))))
    (Eventually.of_forall fun ω => mul_nonneg zero_le_two (responseJ_nonneg _ _ _ (a ω)))
    (gradient_linearResponse_ae hP hκ ν hν e F hF M p q)
  have hGmean : (∫ ω, G ω ∂P.toMeasure) = HilbertVec.ofVec e := by
    change (∫ ω, HilbertVec.ofVec e + F ω ∂P.toMeasure) = _
    rw [integral_add (integrable_const _) ((Lp.memLp F).integrable (by norm_num)), integral_const,
      integral_eq_zero_of_mem_shellPotentialSpace hP hF.1, add_zero, probReal_univ, one_smul]
  have hlmean : (∫ ω, l ω ∂P.toMeasure) =
      ⟪HilbertVec.ofVec p, shellStationaryMeanFlux P ν κ e F⟫_ℝ - vecDot q e := by
    rw [show (∫ ω, l ω ∂P.toMeasure) = _ from integral_sub (hΦ.const_inner _) (hG₁.const_inner _),
      integral_inner hΦ, integral_inner hG₁, hGmean]
    simp only [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    rfl
  rw [integral_shell_volumeAverage hP hl Q, integral_shell_volumeAverage hP hE Q, hlmean] at hres
  change _ ≤ Real.sqrt (∫ ω, ν * ‖G ω‖ ^ 2 ∂P.toMeasure) *
    Real.sqrt (∫ ω, 2 * r (a ω) ∂P.toMeasure) at hres
  rw [integral_const_mul, integral_const_mul, ← integral_map ha.aemeasurable hR.aestronglyMeasurable] at hres
  exact hres

end SpontaneousStochasticity.Grad
