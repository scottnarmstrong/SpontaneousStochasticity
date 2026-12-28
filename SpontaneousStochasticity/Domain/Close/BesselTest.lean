module

public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Evaluation of Sobolev pairings on Schwartz tests -/

public section

namespace SpontaneousStochasticity.Domain

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem domain_bessel_test_eval (s : ℝ) (D : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    besselPotential E ℂ s D φ = D (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ) := by
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourierMultiplierCLM_apply]
  congr 1
  let g := SchwartzMap.smulLeftCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (𝓕 φ)
  let f := SchwartzMap.smulLeftCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (𝓕⁻ φ)
  have hgrow : ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))).HasTemperateGrowth := by fun_prop
  have hf : (f : E → ℂ) = g ∘ LinearIsometryEquiv.neg ℝ := by
    funext x
    change f x = g (-x)
    dsimp [f, g]
    rw [SchwartzMap.smulLeftCLM_apply_apply hgrow, SchwartzMap.smulLeftCLM_apply_apply hgrow,
      SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
    simp only [norm_neg]
  change 𝓕 f = 𝓕⁻ g
  ext x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hf,
    Real.fourier_comp_linearIsometry, Real.fourierInv_eq_fourier_neg]
  rfl

/-- Bessel weighting of a Schwartz test agrees with Bessel weighting
of the distribution induced by that test. -/
theorem domain_bessel_schwartz_toLp [SecondCountableTopology E] (s : ℝ) (φ : 𝓢(E, ℂ)) :
    besselPotential E ℂ s (Lp.toTemperedDistribution (φ.toLp 2 volume)) =
      Lp.toTemperedDistribution ((SchwartzMap.fourierMultiplierCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).toLp 2 volume) := by
  rw [besselPotential, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (by fun_prop : ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))).HasTemperateGrowth) φ

/-- The linear distribution associated to a conjugated L² representative
evaluates as the complex inner product with the weighted test. -/
theorem domain_bessel_conj_lp_eval (s : ℝ) (v : (Lp (α := E) ℂ 2 volume)) (φ : 𝓢(E, ℂ)) :
    besselPotential E ℂ s
      (Lp.toTemperedDistribution (Complex.conjCLE.toContinuousLinearMap.compLp v)) φ =
      ⟪v, (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).toLp 2 volume⟫ := by
  rw [domain_bessel_test_eval, Lp.toTemperedDistribution_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v,
    (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).coeFn_toLp 2 volume] with x hx hφ
  rw [hx, hφ]
  change (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ) x * (starRingEnd ℂ) (v x) = _
  rw [RCLike.inner_apply, mul_comm]

end SpontaneousStochasticity.Domain
