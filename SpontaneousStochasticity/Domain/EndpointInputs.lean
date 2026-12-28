module

public import SpontaneousStochasticity.Endpoint.Logarithmic
public import SpontaneousStochasticity.Domain.EndpointCutoffStream
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # The cutoffs used in the critical commutator estimate -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions Matrix.Norms.Elementwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Localize both inputs to the critical commutator on a common cutoff.
The localized potential has the weaker logarithmic Fourier condition,
and the localized stream is bounded with the sharp dyadic modulus. -/
theorem domain_endpoint_localize {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) {U : Opens (Vec d)} (u : Vec d → ℝ)
    (hu : ∀ ζ : 𝓓(U, ℝ), ∃ w : Lp ℂ 2 (volume : Measure E),
      (∀ᵐ x ∂(volume : Measure E), w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
      MemLogarithmicEndpoint gamma w)
    (χ : 𝓓(U, ℝ)) :
    ∃ ζ : 𝓓(U, ℝ), tsupport (⇑χ) ⊆ interior {x | ζ x = 1} ∧
      (∃ w : Lp ℂ 2 (volume : Measure E),
        (∀ᵐ x ∂(volume : Measure E), w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
        MemLogarithmicEndpoint gamma w) ∧
      let b (x : E) := ζ (WithLp.ofLp x) • anchoredStream hg s (WithLp.ofLp x)
      Continuous b ∧ ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ (∀ x, ‖b x‖ ≤ M) ∧
        ∀ n : ℕ, ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n →
          ‖b x - b y‖ ≤ A * endpointModulus gamma n := by
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff U χ.hasCompactSupport χ.tsupport_subset
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let a : E → ℝ := ζ ∘ e
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := ζ.contDiff.comp e.contDiff
  have hca : HasCompactSupport a := ζ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  exact ⟨ζ, hζ, hu ζ,
    domain_cutoff_stream_endpoint_modulus hg s a ha hca⟩

end SpontaneousStochasticity.Domain
