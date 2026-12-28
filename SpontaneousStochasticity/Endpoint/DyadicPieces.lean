module

public import SpontaneousStochasticity.Endpoint.KernelFourier
public import SpontaneousStochasticity.Endpoint.Logarithmic
public import SpontaneousStochasticity.Endpoint.WeightedSum
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # The logarithmically weighted L² square sum of the dyadic pieces -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory FourierTransform
open scoped ENNReal Convolution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem lintegral_fourier_sq (u : L²) :
    (∫⁻ ξ : E, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume) = ENNReal.ofReal (‖u‖ ^ (2 : ℕ)) := by
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
    ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem existsUnique_dyadicSmooth_fourier (u : L²) (n : ℕ) :
    ∃! w : L², (w : E → ℂ) =ᵐ[volume] dyadicSmooth n u ∧
      (𝓕 w : L²) =ᵐ[volume] fun x : E => dyadicMollifierSymbol n x * (𝓕 u) x := by
  obtain ⟨w, hw, hf⟩ := exists_convolutionLp_fourier_ae (dyadicMollifier_contDiff n)
    (hasCompactSupport_dyadicMollifier n) u
  exact ⟨w, ⟨hw, hf⟩, fun z hz => Lp.ext (hz.1.trans hw.symm)⟩

private theorem existsUnique_deriv_fourier (u : L²) (n : ℕ) (m : E) :
    ∃! w : L², (w : E → ℂ) =ᵐ[volume] (fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m) ∧
      (𝓕 w : L²) =ᵐ[volume] fun x : E => ((2 * Real.pi * Complex.I) *
        Complex.ofReal (inner ℝ x m) * dyadicMollifierSymbol n x) * (𝓕 u) x := by
  obtain ⟨w, hw, hf⟩ := exists_convolutionLp_fourier_ae (dyadicMollifierDeriv_contDiff n m)
    (dyadicMollifierDeriv_hasCompactSupport n m) u
  have he (x : E) := fderiv_dyadicSmooth_apply_of_locallyIntegrable n
    ((Lp.memLp u).locallyIntegrable (by norm_num)) x m
  have hw' : (w : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m := by
    filter_upwards [hw] with x hx
    rw [hx, convolution_lsmul_swap, he]
    rfl
  refine ⟨w, ⟨hw', ?_⟩, fun z hz => Lp.ext (hz.1.trans hw'.symm)⟩
  filter_upwards [hf] with x hx
  rw [hx, show (Complex.ofReal ∘ dyadicMollifierDeriv n m) =
    (fun x => Complex.ofReal (dyadicMollifierDeriv n m x)) from rfl, fourier_dyadicMollifierDeriv]

private theorem symbol_succ_diff (n : ℕ) (ξ : E) :
    dyadicMollifierSymbol (n + 1) ξ - dyadicMollifierSymbol n ξ =
      dyadicMollifierSymbol 0 (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ) -
        dyadicMollifierSymbol 0 ((2 : ℝ) • (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ)) := by
  rw [dyadicMollifierSymbol_scale (n + 1), dyadicMollifierSymbol_scale n]
  have hh : (2 : ℝ) • (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ) = ((2 : ℝ)⁻¹ ^ n) • ξ := by
    rw [smul_smul, pow_succ, ← mul_assoc,
      show (2 : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ n by
        rw [mul_comm (2 : ℝ), mul_assoc, mul_inv_cancel₀ (by norm_num), mul_one]]
  rw [hh]
private theorem lp_fourier_real_smul (a : ℝ) (v : L²) : 𝓕 (a • v) = (a • 𝓕 v : L²) :=
  (Lp.fourierTransformₗᵢ E ℂ).toLinearMap.map_smul_of_tower a v
private theorem lp_fourier_sub (v z : L²) : 𝓕 (v - z) = (𝓕 v - 𝓕 z : L²) :=
  (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _

private theorem pow_critical (gamma : ℝ) (n : ℕ) : (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) =
    (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) * (2 : ℝ)⁻¹ ^ n := by
  have hnegative : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [hnegative, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

end SpontaneousStochasticity.Endpoint
