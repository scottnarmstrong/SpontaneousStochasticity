module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Domain.Close.FluxTestSum
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Localizing the divergence equation on Fourier tests -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open CurrentResults Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open SpontaneousStochasticity.Domain
open scoped Distributions ENNReal SchwartzMap

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

/-- The divergence of a localized current agrees with the generator
on the region where the cutoff is one. -/
theorem local_fourier_divergence {K : Vec d → Mat d} {u v : ScalarL2 (G : Set (Vec d))}
    (θ : ℝ)
    (hdiv : ∀ (φ ζ : 𝓓(G, ℝ)), tsupport (⇑φ) ⊆ interior {x | ζ x = 1} →
      hasDomainFluxPairing θ K (⇑u) (⇑ζ)
        (fun x i => Complex.ofReal (fderiv ℝ (⇑φ) (WithLp.ofLp x) (basisVec i)))
        (Complex.ofReal (-(∫ x in (G : Set (Vec d)), v x * φ x))))
    (hbound : ∀ ζ : 𝓓(G, ℝ), ∃ C, hasDomainGradientSobolevNormLE (-θ) (fun x => ζ x * u x) C)
    (η ζ : 𝓓(G, ℝ)) (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    (J : Fin d → 𝓢'((EuclideanSpace ℝ (Fin d)), ℂ))
    (hJ : isLocalizedDomainFlux θ K (⇑u) η J)
    (φ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφη : tsupport φ ⊆ WithLp.ofLp ⁻¹' interior {x | η x = 1}) :
    let ψ := (hφc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
    (∑ i, J i (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) ψ)).re =
      -(∫ x : (EuclideanSpace ℝ (Fin d)), η (WithLp.ofLp x) * v (WithLp.ofLp x) * φ x) := by
  intro ψ
  let k : Vec d ≃L[ℝ] (EuclideanSpace ℝ (Fin d)) := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  let ρ := φ ∘ k
  have hρt : tsupport ρ ⊆ interior {x | η x = 1} := by
    change closure (k.toHomeomorph ⁻¹' support φ) ⊆ _
    rw [← k.toHomeomorph.preimage_closure (support φ)]
    exact fun x hx => hφη hx
  have hηs : interior {x | η x = 1} ⊆ tsupport (⇑η) := fun x hx =>
    subset_closure (mem_support.mpr (by
      have hx' : η x = 1 := interior_subset (s := {x | η x = 1}) hx
      rw [hx']; exact one_ne_zero))
  let p : 𝓓(G, ℝ) :=
    ⟨ρ, hφ.comp k.contDiff, hφc.comp_homeomorph k.toHomeomorph,
      hρt.trans (hηs.trans η.tsupport_subset)⟩
  have hgrad (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : fderiv ℝ (⇑p) (WithLp.ofLp x) (basisVec i) =
      fderiv ℝ φ x (EuclideanSpace.single (𝕜 := ℝ) i 1) := by
    have H := (hφ.differentiable (by simp) x).hasFDerivAt.comp (WithLp.ofLp x) k.hasFDerivAt
    change HasFDerivAt ρ ((fderiv ℝ φ x).comp k.toContinuousLinearMap) (WithLp.ofLp x) at H
    exact congrFun (congrArg DFunLike.coe H.fderiv) (basisVec i)
  have hLine (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) ψ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) x =
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single (𝕜 := ℝ) i 1)) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have H := Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (EuclideanSpace.single (𝕜 := ℝ) i 1) = _
    rw [H.fderiv]
    rfl
  obtain ⟨_, w, D, hw, hD, _⟩ :=
    hbound ζ
  have hb := domain_flux_pairing_schwartz_vector hηζ hJ w D hw hD
    (fun i => lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) ψ) (fun x i hx => ?_)
  · have H := hdiv p ζ (hρt.trans (hηs.trans hηζ))
    simp only [hLine, hgrad] at H hb
    have he := domain_flux_pairing_value_eq hb H
    have hRe := congrArg Complex.re he
    rw [Complex.ofReal_re] at hRe
    rw [hRe]
    congr 1
    let F (x : Vec d) := η x * v x * φ (k x)
    have hF (x : Vec d) (hx : x ∉ (G : Set (Vec d))) : F x = 0 := by
      have hη : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (η.tsupport_subset h))
      simp only [F, hη, zero_mul]
    have hEq : (fun x => v x * p x) = F := by
      funext x
      by_cases h : x ∈ interior {x | η x = 1}
      · have ht : η x = 1 := interior_subset (s := {x | η x = 1}) h
        simp only [F, ht, one_mul]
        rfl
      · have ht : p x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hρt h'))
        change ρ x = 0 at ht
        simp only [F, show φ (k x) = 0 from ht, mul_zero, show p x = 0 from ht]
    rw [hEq, setIntegral_eq_integral_of_forall_compl_eq_zero hF]
    let m : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
    exact ((PiLp.volume_preserving_ofLp (Fin d)).integral_comp m.measurableEmbedding F).symm
  · rw [hLine x i] at hx
    have ht : x ∈ tsupport φ := by
      by_contra ht
      rw [fderiv_of_notMem_tsupport ℝ ht, zero_apply, Complex.ofReal_zero] at hx
      exact hx rfl
    exact interior_subset (s := {x | η x = 1}) (hφη ht)

end SpontaneousStochasticity.Deductions.FellerEndpoint
