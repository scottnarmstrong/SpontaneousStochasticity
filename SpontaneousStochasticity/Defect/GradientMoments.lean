module

public import SpontaneousStochasticity.Defect.SampleGradient
public import SpontaneousStochasticity.Defect.SampleResponse
import SpontaneousStochasticity.Defect.GradientSubcubes
import SpontaneousStochasticity.Defect.CutoffTiles
import SpontaneousStochasticity.Defect.ExceptionalIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The optimizer second moment and its exceptional-event contribution -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

/-- A square-integrable Euclidean vector on the pointwise product
carrier has integrable squared Euclidean length. -/
theorem finiteCutoff_integrable_vecNormSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Vec d} (h : MemLp X 2 μ) :
    Integrable (fun ω => vecNormSq (X ω)) μ := by
  simp only [vecNormSq, vecDot, ← pow_two]
  exact integrable_finsetSum _ (fun i _ => (h.eval i).integrable_sq)

/-- The converse uses the coordinatewise upper bound by the sum of squares. -/
theorem finiteCutoff_memLp_of_integrable_vecNormSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Vec d} (hX : AEStronglyMeasurable X μ)
    (h : Integrable (fun ω => vecNormSq (X ω)) μ) : MemLp X 2 μ := by
  apply MemLp.of_eval
  intro i
  have hi := (continuous_apply i).comp_aestronglyMeasurable hX
  refine (memLp_two_iff_integrable_sq hi).mpr (h.mono' (hi.pow 2) (Filter.Eventually.of_forall ?_))
  intro ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [vecNormSq, vecDot, ← pow_two]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (X ω j)) (Finset.mem_univ _)

/-- The squared scaled matched gradient is integrable. Its good-part
expectation costs only one power of the ellipticity threshold, and the
bad contribution uses the fourth ellipticity moment. -/
theorem finiteCutoff_sample_gradient_moment {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (e : Vec d) (he : vecNormSq e = 1) {M B ε : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let μ := shellSkewCoeffLaw P ν hκ
    let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
      (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
    let s := Real.sqrt (s₀ : ℝ)
    let Z := fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
    let ζ := fun ω => s • coarseScaleSeparation (a ω) (ha ω) Q (s⁻¹ • e) (s • e)
    eLpNorm Z 4 P.toMeasure ≤ ENNReal.ofReal B →
    P.toMeasure.real {ω | M < Z ω} ≤ ε →
    MemLp ζ 2 P.toMeasure ∧
      (∫ ω, vecNormSq (ζ ω) ∂P.toMeasure) ≤
        2 * M * shellMeanDefect μ Q.scale + 2 * B ^ 2 * Real.sqrt ε := by
  intro a ha μ s₀ s Z ζ hZ₄ hprob
  let J := fun ω => Ch04.restrictionResponseJObservableCubeSet Q (s⁻¹ • e) (s • e) (a ω)
  let Y := fun ω => vecNormSq (ζ ω)
  have hYi (ω : ShellSequence d) : 0 ≤ Y ω := vecNormSq_nonneg _
  have hZi (ω : ShellSequence d) : 0 ≤ Z ω := by
    have hh := finiteCutoff_scaled_blocks_le_ellipticity Q (finiteRangeCoeffFamily hκ ν ω) s₀
      (s := 1 / 48) (by norm_num)
    exact hh.1.trans hh.2.1
  have hs : s ^ 2 = (s₀ : ℝ) := Real.sq_sqrt s₀.2.le
  have hJ (ω : ShellSequence d) : 0 ≤ J ω ∧ J ω ≤ Z ω :=
    finiteCutoff_sample_response_le_ellipticity (a ω) (ha ω) Q s₀ e he
  have hY (ω : ShellSequence d) : Y ω ≤ 2 * Z ω * J ω := by
    have hh := finiteCutoff_mean_gradient_sq_le_response (a ω) (ha ω) Q (s⁻¹ • e) (s • e)
    have h := mul_le_mul_of_nonneg_left hh s₀.2.le
    have hb := (finiteCutoff_scaled_blocks_le_ellipticity Q (finiteRangeCoeffFamily hκ ν ω) s₀
      (s := 1 / 48) (by norm_num)).2.2.2
    change vecNormSq (s • coarseScaleSeparation (a ω) (ha ω) Q (s⁻¹ • e) (s • e)) ≤ _
    rw [vecNormSq_smul, hs]
    refine h.trans ?_
    change (s₀ : ℝ) * (2 * Ch02.coarseSigmaStarInvMatrixNorm Q (finiteRangeCoeffFamily hκ ν ω) * J ω) ≤ _
    calc
      _ = 2 * ((s₀ : ℝ) * Ch02.coarseSigmaStarInvMatrixNorm Q (finiteRangeCoeffFamily hκ ν ω)) * J ω := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (hJ ω).1
  have hY₂ (ω : ShellSequence d) : Y ω ≤ 2 * (Z ω) ^ 2 :=
    (hY ω).trans ((mul_le_mul_of_nonneg_left (hJ ω).2 (mul_nonneg (by norm_num) (hZi ω))).trans_eq (by ring))
  have hζa : AEStronglyMeasurable ζ P.toMeasure :=
    (finiteCutoff_integral_gradient_at_cube hP hκ ν Q (s⁻¹ • e) (s • e)).1.aestronglyMeasurable.const_smul s
  have hYa : AEStronglyMeasurable Y P.toMeasure := by
    simpa only [Y, vecNormSq, vecDot, ← pow_two] using
      Finset.aestronglyMeasurable_fun_sum
        (f := fun i ω => (ζ ω i) ^ 2) Finset.univ
        (fun i _ => ((continuous_apply i).comp_aestronglyMeasurable hζa).pow 2)
  have hZa := finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (s := 1 / 48) (by norm_num) s₀
  have hpow : eLpNorm (fun ω => (Z ω) ^ (2 : ℝ)) 2 P.toMeasure ≤ ENNReal.ofReal (B ^ 2) := by
    have h := eLpNorm_norm_rpow (p := 2) Z hZa (by norm_num : (0 : ℝ) < 2)
    have heq : (fun ω => ‖Z ω‖ ^ (2 : ℝ)) = fun ω => (Z ω) ^ (2 : ℝ) :=
      funext fun ω => by rw [Real.norm_of_nonneg (hZi ω)]
    simp only [heq, ENNReal.ofReal_ofNat,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at h
    rw [h, ← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_le_rpow hZ₄ (by norm_num)
  have hYp : eLpNorm Y 2 P.toMeasure ≤ ENNReal.ofReal (2 * B ^ 2) := by
    have hm : eLpNorm Y 2 P.toMeasure ≤ eLpNorm ((2 : ℝ) • fun ω => (Z ω) ^ (2 : ℝ)) 2 P.toMeasure :=
      eLpNorm_mono_real hYa (fun ω => by
        rw [Real.norm_of_nonneg (hYi ω)]
        change Y ω ≤ 2 * (Z ω) ^ (2 : ℝ)
        simpa only [Real.rpow_two] using hY₂ ω)
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hm
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact hm.trans (mul_le_mul' le_rfl hpow)
  have hYmem : MemLp Y 2 P.toMeasure := hYp.trans_lt ENNReal.ofReal_lt_top
  have hYint : Integrable Y P.toMeasure := hYmem.integrable (by norm_num)
  obtain ⟨hJi, hJint⟩ := finiteCutoff_integral_sample_response hP hκ ν Q e he
  refine ⟨finiteCutoff_memLp_of_integrable_vecNormSq hζa hYint, ?_⟩
  have hgood (ω : ShellSequence d) (hw : ω ∉ {ω | M < Z ω}) : Y ω ≤ 2 * M * J ω :=
    (hY ω).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_gt hw) (by norm_num)) (hJ ω).1)
  have hh := finiteCutoff_integral_good_bad_le hYint hJi (fun ω => (hJ ω).1)
    {ω | M < Z ω} (by positivity : 0 ≤ 2 * M) (by positivity : 0 ≤ 2 * B ^ 2)
    hε hgood hYp hprob hYi
  rw [hJint] at hh
  exact hh

end SpontaneousStochasticity.Defect
