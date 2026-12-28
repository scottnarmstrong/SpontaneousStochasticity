module

public import SpontaneousStochasticity.Riesz.FourierIntegralL2
public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus
import SpontaneousStochasticity.TranslationSpectral.Convolution

/-! # The Fourier transform of a windowed stationary orbit

The Fourier transform of the window is evaluated at the difference
between spatial frequency and stationary spectral frequency.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory BoundedContinuousFunction TranslationSpectral
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Windowing an isometric orbit preserves the integrability exponent of the window. -/
theorem memLp_rieszWindowedOrbit (U : E → H ≃ₗᵢ[ℂ] H)
    (f : H) (hcont : Continuous fun x => U x f)
    {χ : E → ℂ} {p : ℝ≥0∞} (hχ : MemLp χ p volume) :
    MemLp (fun x => χ x • U x f) p volume :=
  (hχ.mul_const ‖f‖).of_le (hχ.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)])

/-- A vector orbit restricted by a scalar L² window. -/
noncomputable def rieszWindowedOrbit (U : E → H ≃ₗᵢ[ℂ] H)
    (f : H) (hcont : Continuous fun x => U x f)
    (χ : E → ℂ) (hχ : MemLp χ 2 volume) : Lp H 2 (volume : Measure E) :=
  (memLp_rieszWindowedOrbit U f hcont hχ).toLp _

omit [CompleteSpace H] in
theorem ae_rieszWindowedOrbit (U : E → H ≃ₗᵢ[ℂ] H)
    (f : H) (hcont : Continuous fun x => U x f) (χ : E → ℂ) (hχ : MemLp χ 2 volume) :
    (rieszWindowedOrbit U f hcont χ hχ : E → H) =ᵐ[volume] fun x => χ x • U x f :=
  (memLp_rieszWindowedOrbit U f hcont hχ).coeFn_toLp

private theorem fourier_windowCharacter (χ : E → ℂ) (w ξ : E) :
    (∫ x, (Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I) * χ x) *
      innerProbChar x ξ) = 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I) * χ x) *
    innerProbChar x ξ = Complex.exp
      ((↑(-2 * Real.pi * ⟪x, w - (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) * Complex.I) * χ x
  rw [innerProbChar_apply, mul_right_comm, ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← Complex.ofReal_add]
  congr 1
  refine congrArg (fun r : ℝ => (r : ℂ)) ?_
  rw [real_inner_comm x ξ, inner_sub_right, real_inner_smul_right]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]
  ring

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- At each spatial frequency, the Fourier integral of the windowed orbit is
the shifted window transform acting on the cyclic vector. -/
theorem fourier_rieszWindowedOrbit_integral (χ : E → ℂ) (hχ : Integrable χ)
    (f : H) (w : E) :
    ∃ hm : MemLp (fun ξ => 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ)) 2
        (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E),
      𝓕 (fun x => χ x • U x f) w =
        unitarySpectralApply U hzero hadd hcont f _ hm := by
  let ψ : E → ℂ := fun x => Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I) * χ x
  have hψ : Integrable ψ := by
    refine hχ.mono ?_ (ae_of_all _ fun x => ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hχ.aestronglyMeasurable
    · change ‖Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I) * χ x‖ ≤ ‖χ x‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨hm, he⟩ := unitarySpectralApply_convolution U hzero hadd hcont f ψ hψ
  simp_rw [show (fun ξ => ∫ x, ψ x * innerProbChar x ξ) =
      fun ξ => 𝓕 χ (w - (2 * Real.pi)⁻¹ • ξ) from funext (fourier_windowCharacter χ w)] at hm he
  refine ⟨hm, Eq.trans ?_ he.symm⟩
  rw [Real.fourier_eq']
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [ψ, mul_smul])

/-- Plancherel's Fourier transform of a windowed orbit agrees with its
integral Fourier transform. -/
theorem ae_fourier_rieszWindowedOrbit (χ : E → ℂ) (h₁ : Integrable χ)
    (h₂ : MemLp χ 2 volume) (f : H) :
    ((𝓕 (rieszWindowedOrbit U f (hcont f) χ h₂) : Lp H 2 (volume : Measure E)) : E → H)
      =ᵐ[volume] 𝓕 (fun x => χ x • U x f) := by
  exact ae_fourier_memLp_two_of_integrable
    (memLp_one_iff_integrable.mp (memLp_rieszWindowedOrbit U f (hcont f) (memLp_one_iff_integrable.mpr h₁)))
    (memLp_rieszWindowedOrbit U f (hcont f) h₂)

end SpontaneousStochasticity.Riesz
