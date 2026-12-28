module

public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Endpoint.Mollifier
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Strong Bessel convergence of the adjoint mollifiers -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function FourierTransform MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal Convolution SchwartzMap Topology

variable {d : ℕ}

private theorem domain_adjoint_smooth_spectral (n : ℕ) (u : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) :
    ∃ v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (v : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume]
      (fun x => ∫ y, dyadicMollifier n (y - x) • u y) ∧
      (𝓕 v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n (-x) * (𝓕 u) x := by
  let k (x : (EuclideanSpace ℝ (Fin d))) := dyadicMollifier n (-x)
  have hc : HasCompactSupport k :=
    (hasCompactSupport_dyadicMollifier n).comp_homeomorph (LinearIsometryEquiv.neg ℝ).toHomeomorph
  have hk : ContDiff ℝ ∞ k :=
    (dyadicMollifier_contDiff n).comp (by fun_prop : ContDiff ℝ ∞ (fun x : (EuclideanSpace ℝ (Fin d)) => -x))
  obtain ⟨v, hv, hf⟩ := exists_convolutionLp_fourier_ae hk hc u
  refine ⟨v, hv.mono (fun x hx => ?_), hf.mono (fun x hx => ?_)⟩
  · rw [hx, convolution_lsmul_swap]
    simp only [k, neg_sub]
  · have H : 𝓕 (Complex.ofReal ∘ k) x = dyadicMollifierSymbol n (-x) := by
      change 𝓕 ((Complex.ofReal ∘ dyadicMollifier n) ∘ LinearIsometryEquiv.neg ℝ) x = _
      rw [Real.fourier_comp_linearIsometry]
      rfl
    rw [hx]
    change 𝓕 (Complex.ofReal ∘ k) x * (𝓕 u) x = _
    rw [H]

private theorem domain_symbol_neg_contraction (n : ℕ) (u v u' v' : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hu : (𝓕 u' : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n (-x) * (𝓕 u) x)
    (hv : (𝓕 v' : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n (-x) * (𝓕 v) x) :
    ‖u' - v'‖ ≤ ‖u - v‖ := by
  rw [← Lp.norm_fourier_eq (u' - v'), ← Lp.norm_fourier_eq (u - v), ← one_mul ‖𝓕 (u - v)‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  rw [show 𝓕 (u' - v') = (𝓕 u' - 𝓕 v' : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) from (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_sub u' v',
    show 𝓕 (u - v) = (𝓕 u - 𝓕 v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) from (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_sub u v]
  filter_upwards [hu, hv, Lp.coeFn_sub (𝓕 u' : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (𝓕 v'), Lp.coeFn_sub (𝓕 u : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (𝓕 v)]
    with x h₁ h₂ h₃ h₄
  rw [h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_dyadicMollifierSymbol_le_one n (-x)) (norm_nonneg _)

/-- The adjoint mollifiers preserve strong convergence of varying
positive-order Bessel representatives. -/
theorem domain_adjoint_smooth_vary_bessel (s : ℝ) (u v : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (v₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hv : ∀ n, besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 (u n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (v n)) (hlim : Tendsto v atTop (𝓝 v₀)) :
    ∃ (u' v' : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)),
      (∀ n, (u' n : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => ∫ y, dyadicMollifier n (y - x) • u n y) ∧
      (∀ n, besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 (u' n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (v' n)) ∧ Tendsto v' atTop (𝓝 v₀) := by
  choose u' hu' huF using fun n => domain_adjoint_smooth_spectral n (u n)
  choose v' _ hvF using fun n => domain_adjoint_smooth_spectral n (v n)
  choose V _ hVF using fun n => domain_adjoint_smooth_spectral n v₀
  refine ⟨u', v', hu', fun n => ?_, ?_⟩
  · apply (Fractional.besselPotential_eq_lp_iff_ae_fourier s (u' n) (v' n)).mpr
    filter_upwards [huF n, hvF n, (Fractional.besselPotential_eq_lp_iff_ae_fourier s (u n) (v n)).mp (hv n)]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, mul_left_comm]
  · have hV := domain_dyadic_symbol_tendsto_l2 (fun x : (EuclideanSpace ℝ (Fin d)) => -x) measurable_neg v₀ V hVF
    have he : Tendsto (fun n => v' n - V n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (hlim.sub (tendsto_const_nhds (x := v₀))).norm
      rw [sub_self, norm_zero] at h
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => domain_symbol_neg_contraction n (v n) v₀ (v' n) (V n) (hvF n) (hVF n)) h
    simpa only [sub_add_cancel, zero_add] using he.add hV

end SpontaneousStochasticity.Domain
