module

public import SpontaneousStochasticity.Deductions.Commutator.Scalar
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Fourier bounds for sharp Sobolev bands -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open Endpoint FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Convolution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem norm_le_of_spectral {s : ℝ} {u v w : L²}
    (hv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ξ : E ∂volume,
      ‖(𝓕 w) ξ‖ ≤ C * (1 + ‖ξ‖ ^ (2 : ℕ)) ^ (s / 2) * ‖(𝓕 u) ξ‖)
    (hpl : ∀ w : L², ‖𝓕 w‖ = ‖w‖) :
    ‖w‖ ≤ C * ‖v‖ := by
  have he := (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv
  have h' : ∀ᵐ ξ : E ∂volume, ‖(𝓕 w) ξ‖ ≤ ‖C • (𝓕 v : L²) ξ‖ := by
    filter_upwards [h, he] with ξ hξ heξ
    rw [norm_smul, Real.norm_of_nonneg hC, heξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact hξ
  have h'' : ∀ᵐ ξ : E ∂volume, ‖(𝓕 w) ξ‖ ≤ ‖(C • (𝓕 v : L²) : L²) ξ‖ := by
    filter_upwards [h', Lp.coeFn_smul C (𝓕 v : L²)] with ξ hh heξ
    exact heξ.symm ▸ hh
  have hnorm := Lp.norm_le_norm_of_ae_le h''
  rwa [hpl, norm_smul, Real.norm_of_nonneg hC, hpl] at hnorm

open Deductions.Commutator

/-- Each sharp Fourier band is controlled by the full Sobolev norm. -/
theorem band_bound {s : ℝ} (hs : 0 ≤ s) {u v : L²}
    (hv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v)
    (l : ℕ) (hpl : ∀ w : L², ‖𝓕 w‖ = ‖w‖) : (2 : ℝ) ^ (s * (l : ℝ)) * ‖band u l‖ ≤ ‖v‖ := by
  let c := (2 : ℝ) ^ (s * (l : ℝ))
  have hc : 0 < c := by unfold c; positivity
  rw [mul_comm, ← le_div_iff₀ hc, div_eq_inv_mul]
  refine norm_le_of_spectral hv (by positivity) ?_ hpl
  filter_upwards [fourier_band u l] with ξ h
  rw [h]
  by_cases hx : ξ ∈ shell l
  · rw [Set.indicator_of_mem hx]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [← div_eq_inv_mul, one_le_div hc]
    have he : (2 : ℝ) ^ l ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
      rcases hx.1 with h|h
      · simp [h]
      · exact (pow_le_pow_left₀ (by positivity) h 2).trans (le_add_of_nonneg_left zero_le_one)
    have H := Real.rpow_le_rpow (by positivity) he hs
    rwa [← Real.rpow_mul (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (l : ℝ), show 1 / 2 * s = s / 2 by ring] at H
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

end SpontaneousStochasticity.Deductions.EndpointRemarks
