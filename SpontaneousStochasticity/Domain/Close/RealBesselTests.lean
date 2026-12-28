module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Domain.Close.BesselTest
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Real Schwartz tests in the Bessel pairing -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap ComplexInnerProductSpace

variable {d : ℕ}

private theorem domain_fourier_conj_neg (f : (EuclideanSpace ℝ (Fin d)) → ℂ) (x : (EuclideanSpace ℝ (Fin d))) :
    (starRingEnd ℂ) (𝓕 f (-x)) = 𝓕 ((starRingEnd ℂ) ∘ f) x := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

/-- Bessel weighting preserves reality of a Schwartz test because its
Fourier symbol is real and even. -/
private theorem domain_bessel_test_is_real (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hφ : ∀ x, (starRingEnd ℂ) (φ x) = φ x) (x : (EuclideanSpace ℝ (Fin d))) :
    (starRingEnd ℂ) (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ x) = SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ x := by
  let ψ := SchwartzMap.smulLeftCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (𝓕 φ)
  have hgrow : ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))).HasTemperateGrowth := by fun_prop
  have hψ : (starRingEnd ℂ) ∘ (⇑ψ) = (⇑ψ) ∘ LinearIsometryEquiv.neg ℝ := by
    funext y
    change (starRingEnd ℂ) (ψ y) = ψ (-y)
    rw [SchwartzMap.smulLeftCLM_apply_apply hgrow, SchwartzMap.smulLeftCLM_apply_apply hgrow]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, norm_neg, SchwartzMap.fourier_coe]
    have h := domain_fourier_conj_neg (⇑φ) (-y)
    rw [neg_neg, show (starRingEnd ℂ) ∘ (⇑φ) = (⇑φ) from funext hφ] at h
    rw [h]
  change (starRingEnd ℂ) ((𝓕⁻ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x) = (𝓕⁻ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, domain_fourier_conj_neg,
    hψ, Real.fourier_comp_linearIsometry]
  rfl

/-- A negative Bessel representative gives the real part of the
distributional pairing by an inner product on a real test. -/
theorem domain_bessel_real_test_eval (s : ℝ) (J : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hJ : besselPotential _ ℂ (-s) J = Lp.toTemperedDistributionCLM ℂ volume 2 v) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hφ : ∀ x, (starRingEnd ℂ) (φ x) = φ x) :
    (J φ).re = (⟪v, (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).toLp 2 volume⟫ : ℂ).re := by
  let c := Complex.conjCLE.toContinuousLinearMap.compLp v
  have hc : Complex.conjCLE.toContinuousLinearMap.compLp c = v := by
    apply Lp.ext
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp c] with x hx hx'
    rw [hx']
    change (starRingEnd ℂ) (c x) = _
    rw [show c x = (starRingEnd ℂ) (v x) from hx, Complex.conj_conj]
  have he : J = besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 v) := ((besselPotential_neg_apply_eq_iff s _ _).mp hJ).symm
  rw [he, ← hc, Lp.toTemperedDistributionCLM_apply, domain_bessel_conj_lp_eval]
  rw [hc]
  let q := (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).toLp 2 volume
  change (⟪c, q⟫ : ℂ).re = (⟪v, q⟫ : ℂ).re
  have hI (p : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) : (∫ x, (inner ℂ (p x) (q x)).re) =
      (∫ x, inner ℂ (p x) (q x)).re := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) p q)
  rw [L2.inner_def, L2.inner_def, ← hI c, ← hI v]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v,
    (SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) φ).coeFn_toLp 2 volume] with x hx hy
  have hr : (starRingEnd ℂ) (q x) = q x := by
    rw [show q x = _ from hy]
    exact domain_bessel_test_is_real s φ hφ x
  rw [show c x = (starRingEnd ℂ) (v x) from hx, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_conj,
    ← hr, ← map_mul, Complex.conj_re, hr]

end SpontaneousStochasticity.Domain
