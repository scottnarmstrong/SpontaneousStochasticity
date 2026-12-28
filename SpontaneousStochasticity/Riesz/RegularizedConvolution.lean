module

public import SpontaneousStochasticity.Riesz.RegularizedSymbol
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
import SpontaneousStochasticity.Riesz.MultiplierLimit
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Mean-square interpretation of Euclidean shell convolutions

The mollified Euclidean operator is the same convolution on spatial
realizations and on the stationary translation representation. Its
L² limit is the positive matrix spectral multiplier.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open Algsuperdiff.Frozen.Assumptions Homogenization
open scoped ENNReal ComplexInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem shellEuclideanTranslation_ae (hP : ShellLaw d gamma cstar P)
    (x : EuclideanSpace ℝ (Fin d)) (f : Lp ℂ 2 P.toMeasure) :
    (shellEuclideanTranslation hP x f : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun j => f (ShellField.translateSequence x.ofLp j) :=
  ae_shellTranslation hP x.ofLp f

private theorem inner_indicatorConstLp_eq_setIntegral {s : Set (ShellSequence d)}
    (hs : MeasurableSet s) (f : Lp ℂ 2 P.toMeasure) :
    ⟪indicatorConstLp 2 hs (measure_ne_top P.toMeasure s) (1 : ℂ), f⟫ =
      ∫ j in s, f j ∂P.toMeasure := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (μ := P.toMeasure) (p := 2)
    (hs := hs) (hμs := measure_ne_top P.toMeasure s) (c := (1 : ℂ))] with j hj
  rw [hj, RCLike.inner_apply']
  by_cases h : j ∈ s <;> simp [h]

private theorem integrable_shellOrbit_smul (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : Integrable φ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ShellSequence d =>
      φ z.1 * f (ShellField.translateSequence z.1.ofLp z.2)) (volume.prod P.toMeasure) := by
  have hf : Integrable (⇑f) P.toMeasure := (Lp.memLp f).integrable (by norm_num)
  have ht : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ShellSequence d =>
      f (ShellField.translateSequence z.1.ofLp z.2)) :=
    (Lp.stronglyMeasurable f).measurable.comp
      (Shell.measurable_translate_joint.comp (measurable_snd.prodMk
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable.comp
          measurable_fst)))
  refine (integrable_prod_iff (hφ.aestronglyMeasurable.comp_fst.mul ht.aestronglyMeasurable)).2
    ⟨ae_of_all _ fun x =>
      ((Shell.measurePreserving_translate hP x.ofLp).integrable_comp_of_integrable hf).const_mul
        (φ x), ?_⟩
  have he (x : EuclideanSpace ℝ (Fin d)) :
      (∫ j, ‖φ x * f (ShellField.translateSequence x.ofLp j)‖ ∂P.toMeasure) =
        ‖φ x‖ * ∫ j, ‖f j‖ ∂P.toMeasure := by
    simp_rw [norm_mul, integral_const_mul]
    let hmp := Shell.measurePreserving_translate hP x.ofLp
    have hm : AEStronglyMeasurable (fun j => ‖f j‖)
        (Measure.map (ShellField.translateSequence x.ofLp) P.toMeasure) := by
      rw [hmp.map_eq]
      exact hf.norm.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  change Integrable (fun x => ∫ j, ‖φ x * f (ShellField.translateSequence x.ofLp j)‖ ∂P.toMeasure)
  simpa only [he] using hφ.norm.mul_const (∫ j, ‖f j‖ ∂P.toMeasure)

/-- The Bochner average of shifted L² classes has the samplewise convolution
as a representative. -/
theorem ae_integral_shellEuclideanTranslation (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : Integrable φ) :
    ((∫ x, φ x • shellEuclideanTranslation hP x f) : Lp ℂ 2 P.toMeasure) =ᵐ[P.toMeasure]
      fun j => ∫ x, φ x * f (ShellField.translateSequence x.ofLp j) := by
  let G (x : EuclideanSpace ℝ (Fin d)) := φ x • shellEuclideanTranslation hP x f
  let w (x : EuclideanSpace ℝ (Fin d)) (j : ShellSequence d) :=
    φ x * f (ShellField.translateSequence x.ofLp j)
  have hG : Integrable G := hφ.smul_bdd ‖f‖
    (continuous_shellEuclideanTranslation hP f).aestronglyMeasurable
    (ae_of_all _ fun x => (LinearIsometryEquiv.norm_map _ _).le)
  have hw : Integrable (Function.uncurry w) (volume.prod P.toMeasure) :=
    integrable_shellOrbit_smul hP f hφ
  change ((∫ x, G x) : Lp ℂ 2 P.toMeasure) =ᵐ[P.toMeasure] fun j => ∫ x, w x j
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact (Lp.memLp _).integrable (by norm_num)
  · exact hw.integral_prod_right
  · intro s hs _
    rw [← inner_indicatorConstLp_eq_setIntegral hs, ← integral_inner hG,
      ← integral_integral_swap (hw.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change ⟪indicatorConstLp 2 hs (measure_ne_top P.toMeasure s) (1 : ℂ), G x⟫ =
      ∫ j in s, w x j ∂P.toMeasure
    rw [inner_indicatorConstLp_eq_setIntegral hs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (φ x) (shellEuclideanTranslation hP x f)),
      ae_restrict_of_ae (shellEuclideanTranslation_ae hP x f)] with j h₁ h₂
    exact h₁.trans (congrArg (fun z : ℂ => φ x * z) h₂)

/-- The Euclidean convolution at the origin with the common Schwartz kernel
is exactly the truncated stationary multiplier. -/
theorem ae_regularizedRieszKernel_multiplier (hP : ShellLaw d gamma cstar P)
    (n : ℕ) (i j : Fin d) (f : Lp ℂ 2 P.toMeasure) :
    unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
        (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
        (regularizedRieszSymbol n i j) (measurable_regularizedRieszSymbol n i j)
        (norm_regularizedRieszSymbol_le n i j) f =ᵐ[P.toMeasure]
      fun ω => ∫ x, regularizedRieszKernel n i j x * f (ShellField.translateSequence x.ofLp ω) := by
  obtain ⟨hm, hc⟩ := shellSpectralApply_convolution hP f
    (regularizedRieszKernel n i j) (regularizedRieszKernel n i j).integrable
  simp_rw [integral_regularizedRieszKernel_character] at hm hc
  rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f hm]
  change shellSpectralApply hP f (regularizedRieszSymbol n i j) hm =ᵐ[P.toMeasure] _
  rw [hc]
  exact ae_integral_shellEuclideanTranslation hP f (regularizedRieszKernel n i j).integrable

/-- The sums of the regularized Euclidean convolution classes converge in
mean square to the stationary matrix multiplier, on each coordinate. -/
theorem tendsto_regularizedRieszConvolution (hP : ShellLaw d gamma cstar P)
    (f : Fin d → Lp ℂ 2 P.toMeasure) (i : Fin d) :
    Tendsto (fun n : ℕ => ∑ j : Fin d, ∫ x,
        regularizedRieszKernel n i j x • shellEuclideanTranslation hP x (f j))
      atTop (𝓝 (shellGradientMultiplier hP f i)) := by
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  apply tendsto_finsetSum
  intro j _
  have he (n : ℕ) : (∫ x, regularizedRieszKernel n i j x • shellEuclideanTranslation hP x (f j)) =
      unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
        (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
        (regularizedRieszSymbol n i j) (measurable_regularizedRieszSymbol n i j)
        (norm_regularizedRieszSymbol_le n i j) (f j) :=
    Lp.ext ((ae_integral_shellEuclideanTranslation hP (f j) (regularizedRieszKernel n i j).integrable).trans
      (ae_regularizedRieszKernel_multiplier hP n i j (f j)).symm)
  simp_rw [he]
  exact tendsto_unitaryBoundedMultiplier_of_bounded_ae (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) (fun n => regularizedRieszSymbol n i j)
    (fun n => measurable_regularizedRieszSymbol n i j) _
    (measurable_complexGradientSymbol_entry i j) (fun n => norm_regularizedRieszSymbol_le n i j)
    (norm_complexGradientSymbol_entry_le i j) (f j) (ae_of_all _ (tendsto_regularizedRieszSymbol i j))

end SpontaneousStochasticity.Riesz
