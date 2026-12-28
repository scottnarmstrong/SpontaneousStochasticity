module

public import SpontaneousStochasticity.Defect.GradientMoments
public import SpontaneousStochasticity.Defect.GradientAverageVariance
import SpontaneousStochasticity.Defect.GradientGood
import SpontaneousStochasticity.Defect.ResponseDefectMean
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The three contributions to the annealed good-event gradient -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open Homogenization.Book.Ch05.Section53
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)

/-- The three terms of the optimizer mean on a common good event are
controlled by the response partition defect, the finite-range variance
and the squared annealed gradient. -/
theorem finiteCutoff_integral_gradient_on_good {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (ν : {v : ℝ // 0 < v}) (Q W : TriadicCube d) (j k : ℕ)
    (hW : W ∈ descendantsAtDepth Q j) (hrt : r ≤ W.scale - (k : ℤ))
    (e : Vec d) (he : vecNormSq e = 1) (G : Set (ShellSequence d)) (hGmeas : MeasurableSet G)
    {M B ε c : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
      (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
    let μ := shellSkewCoeffLaw P ν hκ
    let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
      (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
    let s := Real.sqrt (s₀ : ℝ)
    let Z := fun T ω => relativeCoarseEllipticity T (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
    let ζ := fun T ω => s • coarseScaleSeparation (a ω) (ha ω) T (s⁻¹ • e) (s • e)
    (∀ ω ∈ G, Z Q ω ≤ M) →
    (∀ T ∈ descendantsAtDepth W k, eLpNorm (Z T) 4 P.toMeasure ≤ ENNReal.ofReal B) →
    (∀ T ∈ descendantsAtDepth W k, P.toMeasure.real {ω | M < Z T ω} ≤ ε) →
    MemLp (ζ W) 2 P.toMeasure →
    shellMeanDefect μ r ≤ c →
    let t := W.scale - (k : ℤ)
    let K := ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d
    (∫ ω in G, vecNormSq (ζ W ω) ∂P.toMeasure) ≤
      3 * (2 * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M) *
          (shellMeanDefect μ t - shellMeanDefect μ W.scale) +
        K * (3 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) * (2 * M * shellMeanDefect μ t + 2 * B ^ 2 * Real.sqrt ε) +
        4 * c * shellMeanDefect μ t) := by
  intro a ha μ s₀ s Z ζ hG hZ₄ hprob hWlp hJr t K
  let p := s⁻¹ • e
  let q := s • e
  let A := fun ω i => descendantsAverage W k (fun T => ζ T ω i)
  let m := s • (shellAnnealedInverseStar μ t • q - p)
  let D := fun ω => JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth
    (finiteRangeCoeffFamily hκ ν ω) W k p q
  have ht (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W k) : T.scale = t :=
    scale_eq_sub_of_mem_descendantsAtDepth hT
  have hD := finiteCutoff_integral_response_partition_defect hP hκ ν W k e he
  have hpart (ω : ShellSequence d) (hω : ω ∈ G) :
      vecNormSq (ζ W ω - A ω) ≤ 2 * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M) * D ω :=
    finiteCutoff_scaled_gradient_partition_le (a ω) (ha ω) Q W j k hW s₀ p q (hG ω hω)
  have hζ (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W k) :=
    finiteCutoff_sample_gradient_moment hP hκ ν T e he hM hB hε (hZ₄ T hT) (hprob T hT)
  have hζlp (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W k) : MemLp (ζ T) 2 P.toMeasure :=
    (hζ T hT).1
  have hV (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W k) :
      (∫ ω, vecNormSq (ζ T ω) ∂P.toMeasure) ≤ 2 * M * shellMeanDefect μ t + 2 * B ^ 2 * Real.sqrt ε := by
    rw [← ht T hT]
    exact (hζ T hT).2
  have hlocal (T : TriadicCube d) (_ : T ∈ descendantsAtDepth W k) :
      ∃ Y : ShellSequence d → Vec d,
        @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet T)) _ Y ∧ ζ T =ᵐ[P.toMeasure] Y := by
    obtain ⟨Y, hY, heY⟩ := finiteCutoff_exists_local_gradient hκ ν T p q
    exact ⟨fun ω => s • Y ω, hY.const_smul s, heY.mono (fun _ hw => congrArg (s • ·) hw)⟩
  have hm (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W k) :
      (∫ ω, ζ T ω ∂P.toMeasure) = m := by
    have hh := finiteCutoff_integral_gradient_at_cube hP hκ ν T p q
    change (∫ ω, s • coarseScaleSeparation (a ω) (ha ω) T p q ∂P.toMeasure) = _
    rw [integral_smul, hh.2, ht T hT]
  have hvar := finiteCutoff_gradient_average_variance hκ W k hrt ζ hlocal hζlp m hm hV
  have hmean : vecNormSq m ≤ 4 * c * shellMeanDefect μ t := by
    have hz := finiteCutoff_mean_gradient_sq_le hP hκ ν hrt hJr e he
    have hi := finiteCutoff_integral_mean_gradient hP hκ ν t p q
    change (s₀ : ℝ) * vecNormSq (∫ ω,
      coarseScaleSeparation (a ω) (ha ω) (originCube d t) p q ∂P.toMeasure) ≤ _ at hz
    rw [hi.2] at hz
    dsimp only [m]
    rw [vecNormSq_smul, Real.sq_sqrt s₀.2.le]
    exact hz
  have hWi := finiteCutoff_integrable_vecNormSq hWlp
  have hAi := finiteCutoff_memLp_gradient_average W k ζ hζlp
  have hDi := finiteCutoff_integrable_vecNormSq (hWlp.sub hAi)
  have hpartI : (∫ ω in G, vecNormSq (ζ W ω - A ω) ∂P.toMeasure) ≤
      2 * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M) *
          (shellMeanDefect μ t - shellMeanDefect μ W.scale) := by
    let C := 2 * ((3 : ℝ) ^ (((j + k : ℕ) : ℝ) / 24) * M)
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hdi : Integrable D P.toMeasure := hD.2.1
    have hle : (∫ ω in G, vecNormSq (ζ W ω - A ω) ∂P.toMeasure) ≤
        ∫ ω in G, C * D ω ∂P.toMeasure := by
      apply integral_mono_ae hDi.integrableOn (hdi.const_mul C).integrableOn
      exact (ae_restrict_iff' hGmeas).2 (Filter.Eventually.of_forall hpart)
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hdi (Filter.Eventually.of_forall hD.1)).trans_eq hD.2.2) hC)
  let Y := fun ω => vecNormSq (A ω - m)
  have hvarG : (∫ ω in G, Y ω ∂P.toMeasure) ≤
      K * (3 : ℝ) ^ (-(d : ℝ) * (k : ℝ)) * (2 * M * shellMeanDefect μ t + 2 * B ^ 2 * Real.sqrt ε) :=
    (setIntegral_le_integral hvar.1 (Filter.Eventually.of_forall (fun _ => vecNormSq_nonneg _))).trans hvar.2
  have hconst : (∫ _ in G, vecNormSq m ∂P.toMeasure) ≤ 4 * c * shellMeanDefect μ t :=
    (setIntegral_le_integral (integrable_const _) (Filter.Eventually.of_forall (fun _ => vecNormSq_nonneg _))).trans
      (by simpa only [integral_const, probReal_univ, one_smul] using hmean)
  have hp (ω : ShellSequence d) : vecNormSq (ζ W ω) ≤
      3 * (vecNormSq (ζ W ω - A ω) + Y ω + vecNormSq m) := by
    have h := finiteCutoff_vecNormSq_three (ζ W ω - A ω) (A ω - m) m
    convert h using 2
    abel
  have hbound := integral_mono (μ := P.toMeasure.restrict G) hWi.integrableOn
    (((hDi.add hvar.1).add (integrable_const (vecNormSq m))).const_mul 3).integrableOn hp
  change _ ≤ ∫ ω in G, 3 * (vecNormSq (ζ W ω - A ω) + Y ω + vecNormSq m) ∂P.toMeasure at hbound
  have hi₁ : IntegrableOn (fun ω => vecNormSq (ζ W ω - A ω)) G P.toMeasure := hDi.integrableOn
  have hi₂ : IntegrableOn Y G P.toMeasure := hvar.1.integrableOn
  have hi₃ : IntegrableOn (fun _ => vecNormSq m) G P.toMeasure := (integrable_const _).integrableOn
  have hi₁₂ : IntegrableOn (fun ω => vecNormSq (ζ W ω - A ω) + Y ω) G P.toMeasure := hi₁.add hi₂
  rw [integral_const_mul, integral_add hi₁₂ hi₃, integral_add hi₁ hi₂] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hpartI hvarG) hconst) (by norm_num))

end SpontaneousStochasticity.Defect
