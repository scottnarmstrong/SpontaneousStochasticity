module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.FluxPairing
import SpontaneousStochasticity.Domain.Close.PairingLocality
import SpontaneousStochasticity.Domain.EndpointCutoffStream
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.ModulusHolder

/-! # Localized existence and cutoff independence of the domain flux -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Matrix.Norms.Elementwise

variable {d : ℕ}

/-- Each component of the cutoff anchored stream is a bounded Hölder
multiplier at any order strictly below the stream exponent. -/
theorem domain_cutoff_stream_holder_components {gamma β : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (hβ : 0 < β) (hβg : β < gamma) {G : Opens (Vec d)} (η : 𝓓(G, ℝ)) :
    let A (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) := η (WithLp.ofLp x) * anchoredStream hg s (WithLp.ofLp x) i j
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x i j, ‖A x i j‖ ≤ M) ∧
      ∀ x y i j, ‖A y i j - A x i j‖ ≤ M * ‖y - x‖ ^ β := by
  intro A
  let f : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let a : (EuclideanSpace ℝ (Fin d)) → ℝ := η ∘ f
  let K (x : (EuclideanSpace ℝ (Fin d))) := a x • anchoredStream hg s (WithLp.ofLp x)
  obtain ⟨_, L, R, hL, hR, hbound, hmod⟩ :=
    domain_cutoff_stream_endpoint_modulus hg s a (η.contDiff.comp f.contDiff)
      (η.hasCompactSupport.comp_homeomorph f.toHomeomorph)
  have he (i j : Fin d) := exists_holder_bound_of_endpointModulus hβ hβg (fun x => A x i j)
    L R hL hR
    (fun x => (Matrix.norm_entry_le_entrywise_sup_norm (K x) (i := i) (j := j)).trans (hbound x))
    (fun n x y hxy =>
      (Matrix.norm_entry_le_entrywise_sup_norm (K x - K y) (i := i) (j := j)).trans
        (hmod n x y (by simpa only [norm_sub_rev] using hxy)))
  choose M hM hbound' hmod' using he
  let N := ∑ i, ∑ j, M i j
  have hN (i j : Fin d) : M i j ≤ N :=
    (Finset.single_le_sum (f := M i) (fun k _ => hM i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hM i j) (Finset.mem_univ i))
  refine ⟨N, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hM i j),
    fun x i j => (hbound' i j x).trans (hN i j), fun x y i j => ?_⟩
  exact (hmod' i j x y).trans (mul_le_mul_of_nonneg_right (hN i j) (by positivity))

/-- The subcritical pairing of a compact vector test is independent of the
choice of primitive cutoff, and each compact localization of the flux exists
uniquely. The local gradient membership is the input from Step 2. -/
theorem domain_flux_locality_of_subcritical {gamma θ : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma) {G : Opens (Vec d)} (u : Vec d → ℝ)
    (hgrad : ∀ ζ : 𝓓(G, ℝ), ∃ C, hasDomainGradientSobolevNormLE (-θ) (fun x => ζ x * u x) C) :
    let κ := anchoredStream hg s
    (∀ ψ : 𝓓(G, (EuclideanSpace ℝ (Fin d))), ∃ value : ℂ, ∀ ζ : 𝓓(G, ℝ),
      tsupport (⇑ψ) ⊆ interior {x | ζ x = 1} →
        hasDomainFluxPairing θ κ u (⇑ζ)
          (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) value) ∧
    ∀ η : 𝓓(G, ℝ), ∃! J, isLocalizedDomainFlux θ κ u η J := by
  intro κ
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  obtain ⟨β, hβθ, hβg⟩ := exists_between hθ₂
  have hβ : β ≤ 1 := by linarith only [hg.2, hβg]
  have hβ₀ := hθ.trans hβθ
  constructor
  · intro ψ
    obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G ψ.hasCompactSupport ψ.tsupport_subset
    obtain ⟨M, hM, hA, hAH⟩ := domain_cutoff_stream_holder_components hg s hβ₀ hβg η
    obtain ⟨_, w, D, hw, hD, _⟩ := hgrad η
    let f : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
    let test (i : Fin d) : (EuclideanSpace ℝ (Fin d)) → ℂ := fun x => Complex.ofReal (ψ (f x) i)
    let e (i : Fin d) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have htest (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (test i) :=
      Complex.ofRealCLM.contDiff.comp ((e i).contDiff.comp (ψ.contDiff.comp f.contDiff))
    have hc (i : Fin d) : HasCompactSupport (test i) :=
      ((ψ.hasCompactSupport.comp_homeomorph f.toHomeomorph).comp_left
        (g := e i) (map_zero (e i))).comp_left (g := Complex.ofReal) Complex.ofReal_zero
    let φ (i : Fin d) := (hc i).toSchwartzMap (htest i)
    let p (i : Fin d) := (φ i).toLp 2 volume
    let q (i : Fin d) := (SchwartzMap.fourierMultiplierCLM ℂ
      (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2))) (φ i)).toLp 2 volume
    have hp (i : Fin d) : ∀ᵐ x ∂volume, p i x = test i x := (φ i).coeFn_toLp 2 volume
    have hq (i : Fin d) : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (p i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q i) := domain_bessel_schwartz_toLp θ (φ i)
    let A (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) := η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j
    have hsupp (x : (EuclideanSpace ℝ (Fin d))) (hx : WithLp.ofLp x ∉ tsupport (⇑ψ)) (i : Fin d) : test i x = 0 := by
      change Complex.ofReal (ψ (WithLp.ofLp x) i) = 0
      rw [image_eq_zero_of_notMem_tsupport hx]
      rfl
    have he (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) (hx : test i x ≠ 0) : A x i j = κ (WithLp.ofLp x) i j := by
      have hx' : WithLp.ofLp x ∈ tsupport (⇑ψ) := by
        by_contra hn
        exact hx (hsupp x hn i)
      have hv : η (WithLp.ofLp x) = 1 := interior_subset (s := {x | η x = 1}) (hη hx')
      simp only [A, hv, one_mul]
    obtain ⟨value, hv⟩ :=
      domain_flux_pairing_from_multiplier hθ hβθ hβ κ A M hM hA hAH u (⇑η) w D hw hD
        (fun x i => test i x) p q hp hq he
    refine ⟨value, fun ζ hζ => ?_⟩
    obtain ⟨C, hC⟩ := hgrad ζ
    exact domain_flux_pairing_change_cutoff ψ.hasCompactSupport.isCompact hη hζ hsupp hC hv
  · intro η
    obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
    obtain ⟨_, w, D, hw, hD, _⟩ := hgrad ζ
    obtain ⟨M, hM, hA, hAH⟩ := domain_cutoff_stream_holder_components hg s hβ₀ hβg η
    obtain ⟨J, hJ, hpair⟩ := domain_flux_at_fixed_cutoff hθ hβθ hβ η ζ κ M hM hA hAH
      u w D hw hD
    have hj : isLocalizedDomainFlux θ κ u η J := by
      refine ⟨hJ, fun ζ' hζ' i φ => ?_⟩
      obtain ⟨C, hC⟩ := hgrad ζ'
      refine domain_flux_pairing_change_cutoff η.hasCompactSupport.isCompact hζ hζ' ?_ hC (hpair i φ)
      intro x hx j
      simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, ite_self]
    exact ⟨J, hj, fun _ hj' => domain_localized_flux_unique hj' hj⟩

end SpontaneousStochasticity.Domain
