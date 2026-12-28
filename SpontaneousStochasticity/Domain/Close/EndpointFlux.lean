module

public import SpontaneousStochasticity.Interfaces.Domain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Domain.Close.PairingLocality
import SpontaneousStochasticity.Domain.Close.RealBesselTests
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.PositiveMultiplier

/-! # Identifying the flux of the globally localized endpoint inputs -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal SchwartzMap

variable {d : ℕ}

/-- On real tests in the common region of the cutoffs, the variational
flux of the localized endpoint inputs agrees with the local domain flux. -/
theorem domain_endpoint_flux_agrees {gamma θ : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) (hθ : 0 < θ) (hθg : θ < gamma)
    {G : Opens (Vec d)} (η ξ : 𝓓(G, ℝ)) (u : Vec d → ℝ)
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hJ : isLocalizedDomainFlux θ (anchoredStream hg s) u η J)
    (v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hv : ∀ᵐ x ∂volume, v x = Complex.ofReal (ξ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (T : Fin d → Fin d → ((Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) →L[ℂ] (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))) (Z : Fin d → Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (J' : Fin d → Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hD : ∀ i j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 v)) = Lp.toTemperedDistributionCLM ℂ volume 2 (Z i j))
    (hT : ∀ i j (p q b z : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 p) = Lp.toTemperedDistributionCLM ℂ volume 2 q →
      (∀ᵐ x ∂volume, b x = (ξ (WithLp.ofLp x) * anchoredStream hg s (WithLp.ofLp x) i j) • p x) →
      besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 b) = Lp.toTemperedDistributionCLM ℂ volume 2 z → T i j q = z)
    (hJ' : ∀ i j, besselPotential _ ℂ (-θ) (J' i j) = Lp.toTemperedDistributionCLM ℂ volume 2 (ContinuousLinearMap.adjoint (T i j) (Z i j))) :
    ∀ (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)), (∀ x, (starRingEnd ℂ) (φ x) = φ x) →
      tsupport (⇑φ) ⊆ WithLp.ofLp ⁻¹'
        (interior {x | η x = 1} ∩ interior {x | ξ x = 1}) →
      (J i φ).re = ((∑ j, J' i j) φ).re := by
  let κ := anchoredStream hg s
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  obtain ⟨β, hβθ, hβg⟩ := exists_between hθg
  have hβ : β ≤ 1 := by linarith only [hg.2, hβg]
  obtain ⟨M, hM, hA, hAH⟩ := domain_cutoff_stream_holder_components hg s (hθ.trans hβθ) hβg ξ
  obtain ⟨_, _, hprod⟩ := Endpoint.exists_positive_bessel_multiplier (E := (EuclideanSpace ℝ (Fin d))) hθ hβθ hβ
  intro i φ hφ hφO
  let k : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let K := k '' tsupport (⇑φ)
  have hc : ∀ ζ : 𝓓(G, ℝ), interior {x | ζ x = 1} ⊆ tsupport (⇑ζ) := fun ζ x hx =>
    subset_closure (mem_support.mpr (by
      have hh := interior_subset (s := {x | ζ x = 1}) hx
      rw [show ζ x = 1 from hh]; exact one_ne_zero))
  have hKη : K ⊆ interior {x | η x = 1} := fun x ⟨y, hy, hx⟩ => hx ▸ (hφO hy).1
  have hKξ : K ⊆ interior {x | ξ x = 1} := fun x ⟨y, hy, hx⟩ => hx ▸ (hφO hy).2
  have hKi : IsCompact K :=
    ((k.toHomeomorph.isCompact_preimage.mpr ξ.hasCompactSupport.isCompact).of_isClosed_subset
      (isClosed_tsupport (⇑φ)) (fun x hx => hc ξ (hφO hx).2)).image k.continuous
  let ψ (x : (EuclideanSpace ℝ (Fin d))) (j : Fin d) := if j = i then Complex.ofReal (η (k x)) * φ x else 0
  have hψ (x : (EuclideanSpace ℝ (Fin d))) (hx : WithLp.ofLp x ∉ K) (j : Fin d) : ψ x j = 0 := by
    have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun H => hx ⟨x, H, rfl⟩)
    simp only [ψ, hzero, mul_zero, ite_self]
  have hgrad : hasDomainGradientSobolevNormLE (-θ) (fun x => ξ x * u x)
      (Real.sqrt (∑ j, ‖Z i j‖ ^ 2)) := ⟨v, Z i, hv, hD i, le_rfl⟩
  have hloc := domain_flux_pairing_change_cutoff hKi (hKη.trans ((hc η).trans hζ)) hKξ hψ
    hgrad (hJ.2 ζ hζ i φ)
  let p := φ.toLp 2 volume
  let q := (SchwartzMap.fourierMultiplierCLM ℂ
    (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2))) φ).toLp 2 volume
  have hpq : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 p) = Lp.toTemperedDistributionCLM ℂ volume 2 q := domain_bessel_schwartz_toLp θ φ
  have hentry (j : Fin d) :=
    hprod (fun x => ξ (WithLp.ofLp x) * κ (WithLp.ofLp x) i j) M hM
      (fun x => hA x i j) (fun x y => hAH x y i j) p q hpq
  choose b z hb hz _ using hentry
  have he (j : Fin d) : T i j q = z j := hT i j p q (b j) (z j) hpq (hb j) (hz j)
  have hpair : hasDomainFluxPairing θ κ u (⇑ξ) ψ (∑ j, ⟪Z i j, T i j q⟫) := by
    refine ⟨v, Z i, b, fun j => T i j q, hv, fun j => ⟨hD i j, ?_, ?_⟩, rfl⟩
    filter_upwards [hb j, φ.coeFn_toLp 2 volume] with x hx hpx
    rw [hx, hpx, Complex.real_smul, Finset.sum_eq_single i]
    · by_cases h : x ∈ tsupport (⇑φ)
      · have hη : η (k x) = 1 := interior_subset (s := {x | η x = 1}) (hφO h).1
        have hξ : ξ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ξ x = 1}) (hφO h).2
        simp only [hξ, one_mul, ψ, hη, ite_true, Complex.ofReal_one]
      · simp only [ψ, ite_true, image_eq_zero_of_notMem_tsupport h, mul_zero]
    · intro l _ hl
      simp only [ψ, ite_eq_right hl, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    change besselPotential _ ℂ θ (Lp.toTemperedDistribution (b j)) = Lp.toTemperedDistribution (T i j q)
    rw [he j]
    exact hz j
  rw [domain_flux_pairing_value_eq hloc hpair, sum_apply, Complex.re_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [domain_bessel_real_test_eval θ (J' i j) _ (hJ' i j) φ hφ]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left (T i j) q (Z i j)).symm

end SpontaneousStochasticity.Domain
