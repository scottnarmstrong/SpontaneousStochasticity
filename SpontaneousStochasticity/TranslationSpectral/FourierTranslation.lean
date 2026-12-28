module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Group.Measure

/-! # Fourier covariance of translation on Euclidean L²

This extends the Fourier integral identity from Schwartz functions to Hilbert
space-valued L² by density.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem memLp_fourierPhase (t : E) (f : Lp (α := E) H 2 volume) :
    MemLp (fun ξ => (Real.fourierChar ⟪t, ξ⟫ : ℂ) • f ξ) 2 volume := by
  refine (Lp.memLp f).of_le ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have hc : Continuous (fun ξ => (Real.fourierChar ⟪t, ξ⟫ : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  · simp [norm_smul]

private noncomputable def fourierModulate (t : E) (f : Lp (α := E) H 2 volume) :
    Lp (α := E) H 2 volume :=
  (memLp_fourierPhase t f).toLp _

private theorem ae_fourierModulate (t : E) (f : Lp (α := E) H 2 volume) :
    (fourierModulate t f : E → H) =ᵐ[volume] fun ξ => (Real.fourierChar ⟪t, ξ⟫ : ℂ) • f ξ :=
  (memLp_fourierPhase t f).coeFn_toLp

private theorem isometry_fourierModulate (t : E) :
    Isometry (fourierModulate (H := H) t) := by
  apply Isometry.of_dist_eq
  intro f g
  simp only [dist_eq_norm, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [Lp.coeFn_sub (fourierModulate t f) (fourierModulate t g),
    Lp.coeFn_sub f g, ae_fourierModulate t f, ae_fourierModulate t g] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  simp only [Pi.sub_apply, h₃, h₄, ← smul_sub, norm_smul, Circle.norm_coe, one_mul]

variable [CompleteSpace H]

private theorem fourier_translate_schwartz (t : E) (f : SchwartzMap E H) :
    𝓕 (Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t)
      (f.toLp 2)) = fourierModulate t (𝓕 (f.toLp 2)) := by
  let g := f.compSubConstCLM ℂ (-t)
  have hg (x : E) : g x = f (x + t) := by
    simp only [g, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  have hL : Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t)
      (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2)
      (measurePreserving_add_right volume t), g.coeFn_toLp 2,
      (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2)]
      with x h₁ h₂ h₃
    exact h₁.trans (h₃.trans ((hg x).symm.trans h₂.symm))
  rw [hL, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp 2, (𝓕 f).coeFn_toLp 2,
    ae_fourierModulate t ((𝓕 f).toLp 2)] with ξ h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  change 𝓕 (g : E → H) ξ = (Real.fourierChar ⟪t, ξ⟫ : ℂ) • 𝓕 (f : E → H) ξ
  rw [show (g : E → H) = (f : E → H) ∘ (fun x => x + t) from funext hg]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ E) (f : E → H) t) ξ

/-- On Euclidean L², Fourier transform carries translation by `+t` into
multiplication by the positive Fourier phase. -/
theorem ae_fourier_shell_add_right (t : E) (f : Lp (α := E) H 2 volume) :
    ((𝓕 (Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) f) :
      Lp (α := E) H 2 volume) : E → H) =ᵐ[volume] fun ξ => (Real.fourierChar ⟪t, ξ⟫ : ℂ) • (𝓕 f) ξ := by
  have he : 𝓕 (Lp.compMeasurePreserving (fun x => x + t)
      (measurePreserving_add_right volume t) f) = fourierModulate t (𝓕 f) := by
    apply DenseRange.induction_on (p := fun v =>
      𝓕 (Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) v) =
        fourierModulate t (𝓕 v))
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := H) (p := 2) ENNReal.ofNat_ne_top) f
    · exact isClosed_eq ((Lp.fourierTransformₗᵢ E H).continuous.comp
        (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume t)).continuous)
        ((isometry_fourierModulate t).continuous.comp (Lp.fourierTransformₗᵢ E H).continuous)
    · exact fourier_translate_schwartz t
  rw [he]
  exact ae_fourierModulate t (𝓕 f)

end SpontaneousStochasticity.TranslationSpectral
