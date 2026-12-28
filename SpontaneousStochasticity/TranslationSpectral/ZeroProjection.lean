module

public import SpontaneousStochasticity.TranslationSpectral.ProjectionMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # The zero-frequency projection

Its range is exactly the subspace fixed by every translation. Identifying
that subspace with the constants for the shell law is the ergodicity step.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction Set
open scoped ENNReal ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- Every translation fixes the range of the zero-frequency projection. -/
theorem unitarySpectralProjection_zero_fixed (f : H) (x : E) :
    U x (unitarySpectralProjection U hzero hadd hcont {(0 : E)} (measurableSet_singleton _) f) =
      unitarySpectralProjection U hzero hadd hcont {(0 : E)} (measurableSet_singleton _) f := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let g : Lp ℂ 2 μ := indicatorConstLp 2 (measurableSet_singleton (0 : E)) (measure_ne_top μ _) 1
  simp only [unitarySpectralProjection_apply, unitaryCyclicIsometry_intertwines]
  apply congrArg (unitaryCyclicIsometry U hzero hadd f (hcont f))
  change shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x)) g = g
  apply Lp.ext
  have hg : (g : E → ℂ) =ᵐ[μ] ({(0 : E)} : Set E).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  filter_upwards [ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x)) g,
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar x), hg] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [innerProbChar_apply]
  · simp [hξ]

/-- Every vector fixed by all translations lies in the range of the zero-frequency projection. -/
theorem unitarySpectralProjection_zero_of_fixed (f : H) (hf : ∀ x, U x f = f) :
    unitarySpectralProjection U hzero hadd hcont {(0 : E)} (measurableSet_singleton _) f = f := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let c := ENNReal.ofReal (‖f‖ ^ 2)
  have : IsFiniteMeasure (c • Measure.dirac (0 : E)) :=
    (Measure.dirac (0 : E)).smul_finite ENNReal.ofReal_ne_top
  have he : μ = c • Measure.dirac (0 : E) := by
    apply Measure.ext_of_charFun
    funext x
    change charFun (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) x = _
    rw [charFun_unitaryCoefficientMeasure, hf, inner_self_eq_norm_sq_to_K, charFun_apply,
      integral_smul_measure, integral_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_one,
      Complex.ofReal_pow]
    rfl
  let g : Lp ℂ 2 μ := indicatorConstLp 2 (measurableSet_singleton (0 : E)) (measure_ne_top μ _) 1
  have hg : (g : E → ℂ) =ᵐ[μ] ({(0 : E)} : Set E).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have ha : ∀ᵐ ξ ∂μ, ξ = 0 := by
    rw [he]
    apply Measure.ae_smul_measure _ c
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have hchar : g = shellCharacterLp μ (0 : E) := by
    apply Lp.ext
    filter_upwards [hg, ae_shellCharacterLp μ 0, ha] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp
  rw [unitarySpectralProjection_apply]
  change unitaryCyclicIsometry U hzero hadd f (hcont f) g = _
  rw [hchar, unitaryCyclicIsometry_character, hzero]

end SpontaneousStochasticity.TranslationSpectral
