module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Real integral estimates for squared Bessel norms -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open Homogenization MeasureTheory FourierTransform TemperedDistribution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- The squared Bessel norm has a real integral formula whenever a
representative of the Bessel potential is given. -/
theorem weighted_integral {s : ℝ} {u v : H}
    (hv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ s * ‖𝓕 u x‖ ^ 2) ∧
    (∫ x : E, (1 + ‖x‖ ^ 2) ^ s * ‖𝓕 u x‖ ^ 2) = ‖v‖ ^ 2 := by
  have he : (fun x : E => inner ℝ (𝓕 v x) (𝓕 v x)) =ᵐ[volume]
      (fun x : E => (1 + ‖x‖ ^ 2) ^ s * ‖𝓕 u x‖ ^ 2) := by
    filter_upwards [(Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv] with x hx
    rw [real_inner_self_eq_norm_sq, hx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (𝓕 v) (𝓕 v)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def, real_inner_self_eq_norm_sq, Lp.norm_fourier_eq]

/-- An integrable upper bound for the squared Fourier density gives an
actual L² Bessel representative, including when the upper bound is zero. -/
theorem sobolev_of_majorant {s C : ℝ} {u : H} {f : Vec d → ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x)))
    {b : E → ℝ} (hb : Integrable b)
    (hle : ∀ᵐ x ∂(volume : Measure E), (1 + ‖x‖ ^ 2) ^ s * ‖𝓕 u x‖ ^ 2 ≤ b x)
    (hC : 0 ≤ C) (hbound : (∫ x, b x) ≤ C ^ 2) : HasSobolevNormLE s f C := by
  let W := fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)) * 𝓕 u x
  have hm : AEStronglyMeasurable W volume := by
    have hc : Continuous (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) := by
      have h : Continuous (fun x : E => 1 + ‖x‖ ^ 2) := by fun_prop
      exact Complex.continuous_ofReal.comp (h.rpow_const (fun _ => Or.inl (by positivity)))
    exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hw : MemLp W 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    apply hb.mono' (hm.norm.pow 2)
    filter_upwards [hle] with x hx
    unfold W
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    simpa only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
  let v : H := 𝓕⁻ (hw.toLp W)
  have hv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v := by
    apply (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mpr
    unfold v
    rw [fourier_fourierInv_eq]
    exact hw.coeFn_toLp
  refine ⟨u, v, hu, hv, (sq_le_sq₀ (norm_nonneg _) hC).mp ?_⟩
  obtain ⟨hi, he⟩ := weighted_integral hv
  rw [← he]
  exact (integral_mono_ae hi hb hle).trans hbound

end SpontaneousStochasticity.CurrentResults.Frequencies
