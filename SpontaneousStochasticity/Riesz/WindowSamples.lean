module

public import SpontaneousStochasticity.Riesz.SpatialGradientEntry
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
public import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Riesz.RegularizedConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Sample realizations of the windowed orbit

A bounded sample observable gives a spatial real L² field on every
window. Its coordinate Fourier integrals also represent the Bochner
Fourier transform of the windowed L² orbit.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization EuclideanProjection TranslationSpectral Grad
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Restrict a sample realization to a window in Euclidean coordinates. -/
@[expose] noncomputable def rieszWindowedSample (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : ShellSequence d → HilbertVec d) (ω : ShellSequence d) : Vec d → HilbertVec d :=
  (WithLp.toLp 2 ⁻¹' s).indicator (shellRealization f ω)

private theorem measurable_windowedSample_prod {s : Set (E d)} (hs : MeasurableSet s)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) :
    Measurable (Function.uncurry (rieszWindowedSample s f)) := by
  have h : MeasurableSet (WithLp.toLp 2 ⁻¹' s) :=
    (PiLp.volume_preserving_toLp (Fin d)).measurable hs
  exact (measurable_shellRealization hf).indicator (measurable_snd h)

/-- Spatial Lᵖ membership of a bounded realization restricted to a finite window. -/
theorem memLp_rieszWindowedSample {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) {f : ShellSequence d → HilbertVec d} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) (p : ℝ≥0∞) :
    MemLp (rieszWindowedSample s f ω) p volume := by
  let T := WithLp.toLp 2 ⁻¹' s
  have hm := PiLp.volume_preserving_toLp (Fin d)
  have ht : MeasurableSet T := hm.measurable hs
  have htfin : volume T ≠ ∞ := by
    change volume (WithLp.toLp 2 ⁻¹' s) ≠ ∞
    rw [hm.measure_preimage hs.nullMeasurableSet]
    exact hfin
  let : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using lt_top_iff_ne_top.mpr htfin⟩
  apply (memLp_indicator_iff_restrict ht).mpr
  apply MemLp.of_bound
  · exact ((measurable_shellRealization hf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun x => hB _

/-- The windowed spatial realization as a real L² class. -/
noncomputable def rieszWindowedSampleL2 {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) {f : ShellSequence d → HilbertVec d} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) : SpatialVectorL2 d :=
  (memLp_rieszWindowedSample hs hfin hf hB ω 2).toLp _

theorem ae_rieszWindowedSampleL2 {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) {f : ShellSequence d → HilbertVec d} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B) (ω : ShellSequence d) :
    (⇑(rieszWindowedSampleL2 hs hfin hf hB ω)) =ᵐ[volume] rieszWindowedSample s f ω :=
  MemLp.coeFn_toLp _

/-- The integral Fourier transform of one coordinate of the sample window. -/
@[expose] noncomputable def rieszSampleFourier (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : ShellSequence d → HilbertVec d) (i : Fin d) (ω : ShellSequence d)
    (w : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (rieszWindowedSample s f ω x.ofLp i : ℂ)) w

/-- The sample Fourier integral is jointly measurable in the sample and frequency. -/
theorem measurable_rieszSampleFourier {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) (i : Fin d) :
    Measurable (Function.uncurry (rieszSampleFourier s f i)) := by
  have harg : Measurable (fun z : (ShellSequence d × E d) × E d =>
      (z.1.1, z.2.ofLp)) := (measurable_fst.comp measurable_fst).prodMk
        ((PiLp.volume_preserving_ofLp (Fin d)).measurable.comp measurable_snd)
  have hcoord : Measurable (fun z : (ShellSequence d × E d) × E d =>
      (rieszWindowedSample s f z.1.1 z.2.ofLp i : ℂ)) :=
    ((show Continuous (fun x : HilbertVec d => (x i : ℂ)) from
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).measurable).comp
      ((measurable_windowedSample_prod hs hf).comp harg)
  have hphase : Measurable (fun z : (ShellSequence d × E d) × E d =>
      (Real.fourierChar (-⟪z.2, z.1.2⟫) : ℂ)) := by
    apply (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
    have hc : Continuous (fun z : E d × E d => -⟪z.1, z.2⟫) :=
      (continuous_fst.inner continuous_snd).neg
    exact hc.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (hphase.mul hcoord).stronglyMeasurable.integral_prod_right'.measurable

/-- For each frequency, the Fourier integral of the windowed orbit has the
coordinate transform of the spatial realization as a stationary representative. -/
theorem ae_fourier_windowOrbit_eq_rieszSampleFourier
    (hP : ShellLaw d gamma cstar P)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    (F : Lp (HilbertVec d) 2 P.toMeasure) {f : ShellSequence d → HilbertVec d}
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    let χ := s.indicator (fun _ => (1 : ℂ))
    (𝓕 (fun x => χ x • shellEuclideanTranslation hP x (rieszComplexCoordinate i F)) w :
      ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun ω => rieszSampleFourier s f i ω w := by
  let χ := s.indicator (fun _ => (1 : ℂ))
  let κ (x : E d) := (Real.fourierChar (-⟪x, w⟫) : ℂ) * χ x
  let Fᵢ := rieszComplexCoordinate i F
  have hχ : Integrable χ := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr hfin))
  have hκ : Integrable κ := by
    refine hχ.mono ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable.mul hχ.aestronglyMeasurable
    · change ‖(Real.fourierChar (-⟪x, w⟫) : ℂ) * χ x‖ ≤ ‖χ x‖
      rw [norm_mul, Circle.norm_coe, one_mul]
  have hrepr : (Fᵢ : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun ω => (f ω i : ℂ) :=
    (ae_rieszComplexCoordinate i F).trans (hF.mono fun _ h => congrArg (fun z : HilbertVec d => (z i : ℂ)) h)
  have he : 𝓕 (fun x => χ x • shellEuclideanTranslation hP x Fᵢ) w =
      ∫ x, κ x • shellEuclideanTranslation hP x Fᵢ := by
    simp only [Real.fourier_eq, Circle.smul_def, κ, mul_smul]
    rfl
  change ((𝓕 (fun x => χ x • shellEuclideanTranslation hP x Fᵢ) w :
    Lp ℂ 2 P.toMeasure) : ShellSequence d → ℂ) =ᵐ[P.toMeasure] _
  rw [he]
  filter_upwards [ae_integral_shellEuclideanTranslation hP Fᵢ hκ,
    ae_ae_shellRealization_congr hP hrepr] with ω h₁ h₂
  rw [h₁, rieszSampleFourier, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp h₂] with x hx
  change κ x * shellRealization Fᵢ ω x.ofLp =
    (Real.fourierChar (-⟪x, w⟫) : ℂ) * (rieszWindowedSample s f ω x.ofLp i : ℂ)
  change shellRealization Fᵢ ω x.ofLp = _ at hx
  rw [hx]
  by_cases hh : x ∈ s
  · simp [κ, χ, hh, rieszWindowedSample, shellRealization]
  · simp [κ, χ, hh, rieszWindowedSample]

end SpontaneousStochasticity.Riesz
