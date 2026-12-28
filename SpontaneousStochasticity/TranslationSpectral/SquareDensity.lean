module

public import SpontaneousStochasticity.TranslationSpectral.FourierTranslation
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spectral density for Euclidean translation

The squared norm of the Hilbert-valued Fourier transform supplies the finite
positive measure for the autocorrelation of a Euclidean L² function. The
frequency scaling converts the Fourier convention to that of `charFun`.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set
open scoped FourierTransform ENNReal RealInnerProductSpace ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def fourierSquare (f : Lp (α := E) H 2 volume) (ξ : E) : ℝ≥0∞ :=
  ‖(𝓕 f) ξ‖ₑ ^ (2 : ℕ)

private theorem aemeasurable_fourierSquare (f : Lp (α := E) H 2 volume) :
    AEMeasurable (fourierSquare f) volume := by
  exact ((Lp.aestronglyMeasurable (𝓕 f : Lp (α := E) H 2 volume)).enorm).pow_const _

/-- The Fourier energy measure, in the frequency convention with phase `exp (i ξ ⋅ t)`. -/
noncomputable def fourierEnergyMeasure (f : Lp (α := E) H 2 volume) : Measure E :=
  (volume.withDensity (fourierSquare f)).map (fun ξ => (2 * Real.pi) • ξ)

instance instIsFiniteMeasureFourierEnergy (f : Lp (α := E) H 2 volume) :
    IsFiniteMeasure (fourierEnergyMeasure f) := by
  have : IsFiniteMeasure (volume.withDensity (fourierSquare f)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    let g : Lp (α := E) H 2 volume := 𝓕 f
    have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
    have hi := hg.hasFiniteIntegral
    simp only [hasFiniteIntegral_iff_enorm, enorm_pow, enorm_norm] at hi
    exact hi
  unfold fourierEnergyMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- Matrix coefficient of Euclidean translation obtained from the Fourier energy measure. -/
theorem charFun_fourierEnergyMeasure (f : Lp (α := E) H 2 volume) (t : E) :
    charFun (fourierEnergyMeasure f) t =
      ⟪f, Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) f⟫ := by
  rw [← Lp.inner_fourier_eq, L2.inner_def, charFun_apply, fourierEnergyMeasure]
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_fourierSquare f)
      (ae_of_all _ fun ξ => ENNReal.pow_lt_top (enorm_lt_top : ‖(𝓕 f) ξ‖ₑ < ∞))]
  apply integral_congr_ae
  filter_upwards [ae_fourier_shell_add_right t f] with ξ h
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rw [fourierSquare, ENNReal.toReal_pow, toReal_enorm, real_inner_smul_left, real_inner_comm ξ t,
    Real.fourierChar_apply]
  rw [Complex.real_smul, mul_comm, Complex.ofReal_pow]
  congr 3

/-- The total mass of the Fourier energy measure equals the squared L² norm. -/
theorem fourierEnergyMeasure_univ (f : Lp (α := E) H 2 volume) :
    fourierEnergyMeasure f univ = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h := charFun_fourierEnergyMeasure f (0 : E)
  have he : Lp.compMeasurePreserving (fun x : E => x + 0)
      (measurePreserving_add_right volume 0) f = f := by
    apply Lp.ext
    simpa only [Function.comp_def, add_zero] using
      Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (0 : E))
  rw [he, charFun_zero, inner_self_eq_norm_sq_to_K] at h
  have hr : (fourierEnergyMeasure f).real univ = ‖f‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end SpontaneousStochasticity.TranslationSpectral
