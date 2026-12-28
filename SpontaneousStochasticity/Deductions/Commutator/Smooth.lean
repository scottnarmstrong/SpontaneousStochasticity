module

public import SpontaneousStochasticity.Deductions.Commutator.Gain
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import SpontaneousStochasticity.Endpoint.FourierConvolution

/-! # Smoothed derivatives and their band estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff Real
open Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

@[expose] def derivKernel (a : E → ℝ) (m x : E) := fderiv ℝ a x m

theorem deriv_smooth {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (m : E) :
    ContDiff ℝ ∞ (derivKernel a m) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem convolution_deriv {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {f : E → ℂ} (hf : LocallyIntegrable f volume) (x m : E) :
    fderiv ℝ (a ⋆[mulℝ, volume] f) x m = (derivKernel a m ⋆[mulℝ, volume] f) x := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hk : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right L hf hk x
  rw [← convolution_flip, hd.fderiv, convolution_def, ← convolution_flip (f := derivKernel a m)]
  have hi := (hc.fderiv ℝ).convolutionExists_right
    (L.precompR E) hf (hk.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem fourier_derivKernel {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (m ξ : E) :
    𝓕 (Complex.ofReal ∘ derivKernel a m) ξ = symbol m ξ * 𝓕 (Complex.ofReal ∘ a) ξ := by
  let φ : 𝓢(E, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ha)
  have hd : ⇑(lineDerivOp m φ : 𝓢(E, ℂ)) = Complex.ofReal ∘ derivKernel a m := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h := Complex.ofRealCLM.hasFDerivAt.comp x ((ha.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (Complex.ofRealCLM ∘ a) x m = _
    rw [h.fderiv]
    rfl
  have h := congrArg (fun ψ : 𝓢(E, ℂ) => ψ ξ) (SchwartzMap.fourier_lineDerivOp_eq φ m)
  change 𝓕 (lineDerivOp m φ : 𝓢(E, ℂ)) ξ = _ at h
  rw [SchwartzMap.fourier_coe, hd] at h
  have hg : (fun x : E => inner ℝ x m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [h, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.fourier_coe]
  change (2 * π * Complex.I) * (Complex.ofReal (inner ℝ ξ m) *
    𝓕 (Complex.ofReal ∘ a) ξ) = _
  rw [← mul_assoc]
  rfl

/-- Smoothing commutes with the derivative on each band. -/
theorem smooth_band {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (u : L²) (l : ℕ) {m : E} (hm : ‖m‖ ≤ 1) {C : ℝ} (_hC : 0 ≤ C)
    (hdec : ∀ ξ ∈ shell l, ‖𝓕 (Complex.ofReal ∘ a) ξ‖ ≤ C) :
    ∃ v w : L², lineDerivOp m (ι₂ (band u l)) = ι₂ v ∧
      ‖v‖ ≤ 4 * π * (2 : ℝ) ^ l * ‖band u l‖ ∧
      (w : E → ℂ) =ᵐ[volume] a ⋆[mulℝ, volume] (v : E → ℂ) ∧
      (w : E → ℂ) =ᵐ[volume] (fun x => fderiv ℝ (a ⋆[mulℝ, volume] (band u l : E → ℂ)) x m) ∧
      ‖w‖ ≤ C * ‖v‖ := by
  obtain ⟨v, hv, hvf, hvn⟩ := bernstein u l hm
  obtain ⟨w, hw, hwf⟩ := exists_convolutionLp_fourier_ae ha hc v
  refine ⟨v, w, hv, hvn, hw, ?_, ?_⟩
  · obtain ⟨z, hz, hzf⟩ := exists_convolutionLp_fourier_ae (deriv_smooth ha m)
      (hc.fderiv_apply ℝ m) (band u l)
    have he : w = z := by
      apply (Lp.fourierTransformₗᵢ E ℂ).injective
      apply Lp.ext
      filter_upwards [hwf, hvf, hzf] with ξ h₁ h₂ h₃
      change (𝓕 w) ξ = (𝓕 z) ξ
      rw [h₁, h₂, h₃, fourier_derivKernel ha hc]
      ring
    rw [he]
    exact hz.trans (ae_of_all _ fun x => (convolution_deriv ha hc
      ((Lp.memLp (band u l)).locallyIntegrable (by norm_num)) x m).symm)
  · rw [← Lp.norm_fourier_eq w, ← Lp.norm_fourier_eq v]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hwf, hvf, fourier_band u l] with ξ h₁ h₂ h₃
    by_cases hx : ξ ∈ shell l
    · rw [h₁, norm_mul]
      exact mul_le_mul_of_nonneg_right (hdec ξ hx) (norm_nonneg _)
    · simp [h₁, h₂, h₃, hx]

end

end SpontaneousStochasticity.Deductions.Commutator
