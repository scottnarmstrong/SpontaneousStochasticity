module

public import SpontaneousStochasticity.Riesz.WindowSamples
public import SpontaneousStochasticity.Riesz.PhysicalProjectionSymbol
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Square integrability of sample Fourier data -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization
open scoped ENNReal FourierTransform ComplexInnerProductSpace

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem memLp_sampleFourierInput {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) {f : ShellSequence d → HilbertVec d} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) (i : Fin d) (p : ℝ≥0∞) :
    MemLp (fun x : E d => (rieszWindowedSample s f ω x.ofLp i : ℂ)) p volume := by
  let L : HilbertVec d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  have hm := memLp_rieszWindowedSample hs hfin hf hB ω p
  have hme : AEStronglyMeasurable (fun x : E d => (rieszWindowedSample s f ω x.ofLp i : ℂ)) volume :=
    L.continuous.comp_aestronglyMeasurable
      (hm.aestronglyMeasurable.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d)))
  refine (hm.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))).of_le hme
    (ae_of_all _ fun x => ?_)
  rw [Complex.norm_real]
  exact PiLp.norm_apply_le _ _

/-- The windowed sample integral is the Plancherel transform of the
transported complex coordinate. -/
theorem ae_fourier_rieszSpatialCoordinatePullback_windowedSample
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) (i : Fin d) :
    ((𝓕 (rieszSpatialCoordinatePullback i (rieszWindowedSampleL2 hs hfin hf hB ω)) :
      ProjectionComplexL2 d) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        rieszSampleFourier s f i ω := by
  let φ (x : E d) := (rieszWindowedSample s f ω x.ofLp i : ℂ)
  have h₁ : Integrable φ :=
    memLp_one_iff_integrable.mp (memLp_sampleFourierInput hs hfin hf hB ω i 1)
  have h₂ : MemLp φ 2 volume := memLp_sampleFourierInput hs hfin hf hB ω i 2
  have he : rieszSpatialCoordinatePullback i (rieszWindowedSampleL2 hs hfin hf hB ω) =
      h₂.toLp φ := by
    refine Lp.ext ((ae_rieszSpatialCoordinatePullback i _).trans ?_)
    have h := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
      (ae_rieszWindowedSampleL2 hs hfin hf hB ω)
    have he' : (fun x : E d => (rieszWindowedSampleL2 hs hfin hf hB ω x.ofLp i : ℂ)) =ᵐ[volume] φ :=
      h.mono fun _ hx => congrArg (fun z : HilbertVec d => (z i : ℂ)) hx
    exact he'.trans h₂.coeFn_toLp.symm
  rw [he]
  exact ae_fourier_memLp_two_of_integrable h₁ h₂

private theorem integral_norm_sq_fourier_eq (g : ProjectionComplexL2 d) :
    (∫ x, ‖(𝓕 g) x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h (F : ProjectionComplexL2 d) : ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) = ⟪F, F⟫ := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (Complex.ofReal_pow ‖F x‖ 2).trans (inner_self_eq_norm_sq_to_K (F x)).symm)
  rw [h, h, Lp.inner_fourier_eq]

/-- Every sample coordinate transform is in L², with square integral
bounded by the size of the original window and the pointwise input bound. -/
theorem integrable_norm_sq_rieszSampleFourier
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) (i : Fin d) :
    Integrable (fun w => ‖rieszSampleFourier s f i ω w‖ ^ 2) ∧
      (∫ w, ‖rieszSampleFourier s f i ω w‖ ^ 2) ≤ (volume s).toReal * B ^ 2 := by
  let F := rieszWindowedSampleL2 hs hfin hf hB ω
  let g := rieszSpatialCoordinatePullback i F
  have h := (ae_fourier_rieszSpatialCoordinatePullback_windowedSample hs hfin hf hB ω i).mono
    fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he
  let G : ProjectionComplexL2 d := 𝓕 g
  refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)).congr h, ?_⟩
  rw [← integral_congr_ae h, integral_norm_sq_fourier_eq]
  have hg := (ae_rieszSpatialCoordinatePullback i F).trans
    (((PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
      (ae_rieszWindowedSampleL2 hs hfin hf hB ω)).mono
      fun _ he => congrArg (fun z : HilbertVec d => (z i : ℂ)) he)
  have hi : Integrable (s.indicator (fun _ => B ^ 2)) volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr hfin))
  have hle : (∫ w, ‖g w‖ ^ 2) ≤ ∫ w, s.indicator (fun _ => B ^ 2) w := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    filter_upwards [hg] with x hx
    change ‖g x‖ ^ 2 ≤ s.indicator (fun _ => B ^ 2) x
    rw [hx, Complex.norm_real]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
      change ‖((WithLp.toLp 2 ⁻¹' s).indicator (Grad.shellRealization f ω) x.ofLp) i‖ ^ 2 ≤ _
      rw [Set.indicator_of_mem (show x.ofLp ∈ WithLp.toLp 2 ⁻¹' s from hxs)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ i).trans (hB _)) _
    · rw [Set.indicator_of_notMem hxs]
      change ‖((WithLp.toLp 2 ⁻¹' s).indicator (Grad.shellRealization f ω) x.ofLp) i‖ ^ 2 ≤ _
      rw [Set.indicator_of_notMem (show x.ofLp ∉ WithLp.toLp 2 ⁻¹' s from hxs)]
      simp
  refine hle.trans_eq ?_
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def]

end SpontaneousStochasticity.Riesz
