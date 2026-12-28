module

public import SpontaneousStochasticity.Riesz.WindowSampleEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The spatial projection pairing averaged over the shell law -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization TranslationSpectral
open scoped ENNReal FourierTransform ComplexConjugate

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Pairing

variable {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
  {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
  {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B)

include hs hfin hf hA in
private theorem integrable_prod_sampleFourierEnergy (i : Fin d) :
    Integrable (fun z : ShellSequence d × E d => ‖rieszSampleFourier s f i z.1 z.2‖ ^ 2)
      (P.toMeasure.prod volume) := by
  let e (z : ShellSequence d × E d) := ‖rieszSampleFourier s f i z.1 z.2‖ ^ 2
  have he : AEStronglyMeasurable e (P.toMeasure.prod volume) :=
    ((measurable_rieszSampleFourier hs hf i).norm.pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff he).2 ⟨ae_of_all _ fun ω =>
    (integrable_norm_sq_rieszSampleFourier hs hfin hf hA ω i).1, ?_⟩
  have hm : AEStronglyMeasurable (fun ω => ∫ w, ‖e (ω, w)‖) P.toMeasure :=
    he.norm.integral_prod_right'
  refine (integrable_const ((volume s).toReal * A ^ 2)).mono hm ?_
  refine ae_of_all _ fun ω => ?_
  have hnon (w : E d) : 0 ≤ e (ω, w) := sq_nonneg _
  simp_rw [Real.norm_of_nonneg (hnon _)]
  rw [Real.norm_of_nonneg (integral_nonneg hnon),
    Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  exact (integrable_norm_sq_rieszSampleFourier hs hfin hf hA ω i).2

private noncomputable def sampleFourierPair (s : Set (E d))
    (f g : ShellSequence d → HilbertVec d) (i j : Fin d) (ω : ShellSequence d) (w : E d) : ℂ :=
  conj (rieszSampleFourier s g i ω w) *
    ((euclideanGradientSymbol w i j : ℂ) * rieszSampleFourier s f j ω w)

include hs hfin hf hg hA hB in
private theorem integrable_sampleFourierPair (i j : Fin d) :
    Integrable (Function.uncurry (sampleFourierPair s f g i j)) (P.toMeasure.prod volume) := by
  have hfE := integrable_prod_sampleFourierEnergy (P := P) hs hfin hf hA j
  have hgE := integrable_prod_sampleFourierEnergy (P := P) hs hfin hg hB i
  have hm : Measurable (Function.uncurry (sampleFourierPair s f g i j)) :=
    (Complex.continuous_conj.measurable.comp (measurable_rieszSampleFourier hs hg i)).mul
      (((measurable_complexGradientSymbol_entry i j).comp measurable_snd).mul
        (measurable_rieszSampleFourier hs hf j))
  refine (hgE.add hfE).mono hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖conj (rieszSampleFourier s g i z.1 z.2) *
      ((euclideanGradientSymbol z.2 i j : ℂ) * rieszSampleFourier s f j z.1 z.2)‖ ≤
    ‖‖rieszSampleFourier s g i z.1 z.2‖ ^ 2 + ‖rieszSampleFourier s f j z.1 z.2‖ ^ 2‖
  rw [norm_mul, norm_mul, Complex.norm_conj, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h := mul_le_mul_of_nonneg_right (norm_complexGradientSymbol_entry_le i j z.2)
    (norm_nonneg (rieszSampleFourier s f j z.1 z.2))
  rw [one_mul] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (‖rieszSampleFourier s g i z.1 z.2‖ -
    ‖rieszSampleFourier s f j z.1 z.2‖),
    sq_nonneg ‖rieszSampleFourier s g i z.1 z.2‖, sq_nonneg ‖rieszSampleFourier s f j z.1 z.2‖]

private theorem inner_rieszSpatialCoordinatePullback (F G : SpatialVectorL2 d) (i : Fin d) :
    inner ℂ (rieszSpatialCoordinatePullback i F) (rieszSpatialCoordinatePullback i G) =
      inner ℂ (rieszComplexCoordinate i F) (rieszComplexCoordinate i G) := by
  let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ WithLp.ofLp
    (PiLp.volume_preserving_ofLp (Fin d))
  have h (F : SpatialVectorL2 d) : rieszSpatialCoordinatePullback i F =
      L (rieszComplexCoordinate i F) := by
    refine Lp.ext ((ae_rieszSpatialCoordinatePullback i F).trans ?_)
    exact ((Lp.coeFn_compMeasurePreserving _ (PiLp.volume_preserving_ofLp (Fin d))).trans
      ((PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
        (ae_rieszComplexCoordinate i F))).symm
  rw [h F, h G, LinearIsometry.inner_map_map]

private theorem inner_spatialSamples_eq_real_sampleFourierPair (hd : 2 ≤ d) (ω : ShellSequence d) :
    inner ℝ (rieszWindowedSampleL2 hs hfin hg hB ω)
      (euclideanGradientProjection d (rieszWindowedSampleL2 hs hfin hf hA ω)) =
        (∑ i : Fin d, ∑ j : Fin d, ∫ w, sampleFourierPair s f g i j ω w).re := by
  let F := rieszWindowedSampleL2 hs hfin hf hA ω
  let G := rieszWindowedSampleL2 hs hfin hg hB ω
  let Q := euclideanGradientProjection d F
  have h (i : Fin d) :
      inner ℂ (rieszComplexCoordinate i G) (rieszComplexCoordinate i Q) =
        ∑ j : Fin d, ∫ w, sampleFourierPair s f g i j ω w := by
    rw [← inner_rieszSpatialCoordinatePullback, ← Lp.inner_fourier_eq, L2.inner_def,
      ← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [euclideanGradientProjection_physicalFourier hd F,
        ae_fourier_rieszSpatialCoordinatePullback_windowedSample hs hfin hg hB ω i,
        ae_all_iff.2 (fun j => ae_fourier_rieszSpatialCoordinatePullback_windowedSample hs hfin hf hA ω j)]
        with w h₁ h₂ h₃
      rw [RCLike.inner_apply']
      change conj ((𝓕 (rieszSpatialCoordinatePullback i (rieszWindowedSampleL2 hs hfin hg hB ω)) :
        ProjectionComplexL2 d) w) *
        (𝓕 (rieszSpatialCoordinatePullback i (euclideanGradientProjection d F)) :
          ProjectionComplexL2 d) w = _
      rw [h₂, h₁ i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj : (𝓕 (rieszSpatialCoordinatePullback j F) : ProjectionComplexL2 d) w =
          rieszSampleFourier s f j ω w := h₃ j
      rw [hj]
      rfl
    · intro j _
      let Gᵢ : ProjectionComplexL2 d := 𝓕 (rieszSpatialCoordinatePullback i G)
      let Fⱼ : ProjectionComplexL2 d := 𝓕 (rieszSpatialCoordinatePullback j F)
      have h₁ : MemLp (fun w => conj (Gᵢ w)) 2 volume :=
        (Lp.memLp Gᵢ).of_le (Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)) (ae_of_all _ fun _ => (Complex.norm_conj _).le)
      have h₂ : MemLp (fun w => (euclideanGradientSymbol w i j : ℂ) * Fⱼ w) 2 volume :=
        (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2
          (memLp_top_of_bound (measurable_complexGradientSymbol_entry i j).aestronglyMeasurable
            1 (ae_of_all _ (norm_complexGradientSymbol_entry_le i j))) (Lp.memLp Fⱼ)
      refine (h₁.integrable_mul h₂).congr ?_
      filter_upwards [ae_fourier_rieszSpatialCoordinatePullback_windowedSample hs hfin hg hB ω i,
        ae_fourier_rieszSpatialCoordinatePullback_windowedSample hs hfin hf hA ω j] with w hG hF
      change conj (Gᵢ w) * ((euclideanGradientSymbol w i j : ℂ) * Fⱼ w) = _
      exact congrArg₂ (fun a b : ℂ => conj a * ((euclideanGradientSymbol w i j : ℂ) * b)) hG hF
  change inner ℝ G Q = _
  rw [← rieszRealVector_complexCoordinate Q, inner_rieszRealVector]
  simp_rw [h]

include hf hg hA hB in
private theorem windowPairing_entry (hP : ShellLaw d gamma cstar P)
    (F G : Lp (HilbertVec d) 2 P.toMeasure)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g) (i j : Fin d) :
    let χ := s.indicator (fun _ => (1 : ℂ))
    let h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr hfin)
    inner ℂ (rieszWindowedOrbit (shellEuclideanTranslation hP) (rieszComplexCoordinate i G)
        (continuous_shellEuclideanTranslation hP _) χ h₂)
      (rieszSpatialGradientEntry i j (rieszWindowedOrbit (shellEuclideanTranslation hP)
        (rieszComplexCoordinate j F) (continuous_shellEuclideanTranslation hP _) χ h₂)) =
      ∫ ω, (∫ w, sampleFourierPair s f g i j ω w) ∂P.toMeasure := by
  dsimp only
  let χ := s.indicator (fun _ => (1 : ℂ))
  have hχ : Integrable χ := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr hfin))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr hfin)
  let W := rieszWindowedOrbit (shellEuclideanTranslation hP) (rieszComplexCoordinate j F)
    (continuous_shellEuclideanTranslation hP _) χ h₂
  let Z := rieszWindowedOrbit (shellEuclideanTranslation hP) (rieszComplexCoordinate i G)
    (continuous_shellEuclideanTranslation hP _) χ h₂
  change inner ℂ Z (rieszSpatialGradientEntry i j W) = (∫ ω, (∫ w, sampleFourierPair s f g i j ω w) ∂P.toMeasure)
  rw [integral_integral_swap (integrable_sampleFourierPair (P := P) hs hfin hf hg hA hB i j),
    ← Lp.inner_fourier_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_fourier_rieszSpatialMultiplier (measurable_complexGradientSymbol_entry i j)
    (norm_complexGradientSymbol_entry_le i j) W,
    ae_fourier_rieszWindowedOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP)
      χ hχ h₂ (rieszComplexCoordinate i G),
    ae_fourier_rieszWindowedOrbit (shellEuclideanTranslation hP) (continuous_shellEuclideanTranslation hP)
      χ hχ h₂ (rieszComplexCoordinate j F)] with w h₁ h₂' h₃
  change inner ℂ (𝓕 Z w) (𝓕 (rieszSpatialGradientEntry i j W) w) = _
  rw [show 𝓕 Z w = _ from h₂', show 𝓕 (rieszSpatialGradientEntry i j W) w = _ from h₁, h₃,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_fourier_windowOrbit_eq_rieszSampleFourier hP hs hfin F hF j w,
    ae_fourier_windowOrbit_eq_rieszSampleFourier hP hs hfin G hG i w,
    Lp.coeFn_smul (euclideanGradientSymbol w i j : ℂ)
      (𝓕 (fun x => χ x • shellEuclideanTranslation hP x (rieszComplexCoordinate j F)) w)]
    with ω hF' hG' hsm
  rw [RCLike.inner_apply', hG', hsm, Pi.smul_apply, hF']
  rfl

end Pairing

end SpontaneousStochasticity.Riesz
