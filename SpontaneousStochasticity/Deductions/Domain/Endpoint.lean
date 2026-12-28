module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Endpoint.Logarithmic
import SpontaneousStochasticity.Domain.Close.EndpointFlux
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Domain.Close.RealCommutatorLocality
import SpontaneousStochasticity.Domain.EndpointDefect
import SpontaneousStochasticity.Domain.EndpointInputs
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The endpoint commutator has zero defect -/

public section

namespace SpontaneousStochasticity.Deductions.Domain

open SpontaneousStochasticity.Domain
open Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology Matrix.Norms.Elementwise Convolution

variable {d : ℕ}

/-- Local replacement in the commutator and summability from Lemma 10.8. -/
theorem endpoint_commutator_localize
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum)) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) {G U : Opens (Vec d)} (hUG : U ≤ G)
    (u : Vec d → ℝ)
    (hu : ∀ ξ : 𝓓(U, ℝ), ∃ w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (∀ᵐ x ∂volume,
      w x = Complex.ofReal (ξ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧ MemLogarithmicEndpoint gamma w)
    (χ : 𝓓(U, ℝ)) (η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux (3 * gamma / 4) (anchoredStream hg s) u η J) :
    ∃ (ξ : 𝓓(U, ℝ)) (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (J' : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      tsupport (⇑χ) ⊆ interior {x | ξ x = 1} ∧
      (∀ᵐ x ∂volume, w x = Complex.ofReal (ξ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
      MemLogarithmicEndpoint gamma w ∧
      let I := domainCommutatorIntegral (fun x => ξ x • anchoredStream hg s x) (fun x => ξ x * u x)
        (⇑χ) (1 : Vec d → ℝ) J'
      (domainCommutatorIntegral (anchoredStream hg s) u (⇑χ) (⇑η) J =ᶠ[atTop] I) ∧
      ∃ F H : ℕ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℂ (Fin d)), (∀ n, MemLp (F n) 2 volume) ∧ (∀ n, MemLp (H n) 2 volume) ∧
        Summable (fun n => lpNorm (F n) 2 volume * lpNorm (H n) 2 volume / (1 + (n : ℝ))) ∧
        ∀ n, I n = ∫ x : (EuclideanSpace ℝ (Fin d)), χ (WithLp.ofLp x) * vecDot
          (fun i => (F n x i).re) (fun i => (H n x i).re) := by
  obtain ⟨ξ, hξ, ⟨w, hw, hwlog⟩, hκ, A, M, hA, hM, hbound, hmod⟩ :=
    domain_endpoint_localize hg s u hu χ
  let ξG : 𝓓(G, ℝ) := ⟨ξ, ξ.contDiff, ξ.hasCompactSupport, ξ.tsupport_subset.trans hUG⟩
  let κ := anchoredStream hg s
  let κ' : Vec d → Mat d := fun x => ξ x • κ x
  let w' : Vec d → ℝ := fun x => ξ x * u x
  let b (x : (EuclideanSpace ℝ (Fin d))) := κ' (WithLp.ofLp x)
  obtain ⟨b₀, hb₀, hcont, hsum₀⟩ :=
    h10 hg.1 (by linarith only [hg.2]) b hκ.measurable A M hA hM
      (.of_forall hbound) (fun l y hy => .of_forall fun x =>
        hmod l (x - y) x (by rw [show x - y - x = -y by abel, norm_neg]; exact hy))
  have heq_b : b₀ = b := Measure.eq_of_ae_eq hb₀ hcont hκ
  obtain ⟨T, Q, z, hQ, hmem, hsum⟩ := hsum₀ w hwlog
  rw [heq_b] at hmem hsum
  let J' (i : Fin d) := ∑ j, Q i j
  let k : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let K := k ⁻¹' tsupport (⇑χ)
  let O := k ⁻¹' (interior {x | η x = 1} ∩ interior {x | ξ x = 1})
  have hK : IsCompact K := k.toHomeomorph.isCompact_preimage.mpr χ.hasCompactSupport.isCompact
  have hO : IsOpen O := (isOpen_interior.inter isOpen_interior).preimage k.continuous
  have hKO : K ⊆ O := fun _ hx => ⟨hχη hx, hξ hx⟩
  have hχ (x : (EuclideanSpace ℝ (Fin d))) (hx : x ∈ support (fun y : (EuclideanSpace ℝ (Fin d)) => χ (WithLp.ofLp y))) : x ∈ K :=
    subset_closure hx
  have hκ' : EqOn (fun x : (EuclideanSpace ℝ (Fin d)) => κ (WithLp.ofLp x)) b O := by
    intro x hx
    have hξx : ξ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ξ x = 1}) hx.2
    simp only [b, κ', hξx, one_smul]
  have hw' : EqOn (fun x : (EuclideanSpace ℝ (Fin d)) => η (WithLp.ofLp x) * u (WithLp.ofLp x))
      (fun x => (1 : Vec d → ℝ) (WithLp.ofLp x) * w' (WithLp.ofLp x)) O := by
    intro x hx
    have hηx : η (WithLp.ofLp x) = 1 := interior_subset (s := {x | η x = 1}) hx.1
    have hξx : ξ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ξ x = 1}) hx.2
    simp only [w', hηx, hξx, Pi.one_apply, one_mul]
  have hθ : 0 < 3 * gamma / 4 := by linarith only [hg.1]
  have hθg : 3 * gamma / 4 < gamma := by linarith only [hg.1]
  have hej := domain_endpoint_flux_agrees hg s hθ hθg η ξG u J hJ w hw T z Q
    (fun i j => (hQ i j).1) (fun i j => (hQ i j).2.1) (fun i j => (hQ i j).2.2)
  have heq := domain_commutator_eventually_eq_real_tests hK hO hKO (fun _ hx => hχ _ hx) hκ' hw'
    (fun i φ hφ hφO => hej i φ hφ hφO)
  let g (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) :=
    fderiv ℝ (dyadicSmooth n (w : (EuclideanSpace ℝ (Fin d)) → ℂ)) x (EuclideanSpace.single (𝕜 := ℝ) i 1)
  let F (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℂ (Fin d)) := WithLp.toLp 2 (fun i =>
    dyadicSmoothDistribution n (J' i) x - ∑ j, b x i j • g n x j)
  let H (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℂ (Fin d)) := WithLp.toLp 2 (g n x)
  have hreal (n : ℕ) :
      dyadicSmooth n (w : (EuclideanSpace ℝ (Fin d)) → ℂ) =
        Complex.ofRealCLM ∘ dyadicSmooth n (fun x : (EuclideanSpace ℝ (Fin d)) => w' (WithLp.ofLp x)) := by
    funext x
    exact (congrFun (convolution_congr _ EventuallyEq.rfl hw) x).trans
      (domain_ofReal_dyadic_smooth n (fun x => w' (WithLp.ofLp x)) x)
  have hgre (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : (g n x i).re =
      fderiv ℝ (dyadicSmooth n (fun y : (EuclideanSpace ℝ (Fin d)) => w' (WithLp.ofLp y))) x (EuclideanSpace.single (𝕜 := ℝ) i 1) := by
    let V := dyadicSmooth n (fun y : (EuclideanSpace ℝ (Fin d)) => w' (WithLp.ofLp y))
    have hV : ContDiff ℝ (⊤ : ℕ∞) V := contDiff_dyadicSmooth_of_locallyIntegrable n
      (domain_real_density_locallyIntegrable w (fun x => w' (WithLp.ofLp x)) hw)
    change (fderiv ℝ (dyadicSmooth n (w : (EuclideanSpace ℝ (Fin d)) → ℂ)) x (EuclideanSpace.single (𝕜 := ℝ) i 1)).re = _
    rw [hreal n, (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hV.differentiable (by simp) x).hasFDerivAt)).fderiv]
    rfl
  have heInt (n : ℕ) :
      domainCommutatorIntegral κ' w' (⇑χ) (1 : Vec d → ℝ) J' n =
        ∫ x : (EuclideanSpace ℝ (Fin d)), χ (WithLp.ofLp x) * vecDot
          (fun i => (F n x i).re) (fun i => (H n x i).re) := by
    unfold domainCommutatorIntegral
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [Pi.one_apply, one_mul]
    congr 2
    · funext i
      change ((dyadicSmoothDistribution n (J' i) x).re -
        matVecMul (b x) (fun j => fderiv ℝ (dyadicSmooth n
          (fun y : (EuclideanSpace ℝ (Fin d)) => w' (WithLp.ofLp y))) x (EuclideanSpace.single (𝕜 := ℝ) j 1)) i) =
        (dyadicSmoothDistribution n (J' i) x - ∑ j, b x i j • g n x j).re
      simp only [Complex.sub_re, Complex.re_sum, Complex.smul_re, matVecMul, hgre, smul_eq_mul]
    · funext i
      exact (hgre n x i).symm
  exact ⟨ξ, w, J', hξ, hw, hwlog, heq, F, H, fun n => (hmem n).1, fun n => (hmem n).2, hsum, heInt⟩

/-- Proposition 2.16, with the logarithmically weakened endpoint condition.
The local commutator agrees eventually with the one from the globally
localized inputs, so its convergent defect must vanish. -/
theorem endpoint_commutator_zero
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum)) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) {G U : Opens (Vec d)} (hUG : U ≤ G)
    (u : Vec d → ℝ)
    (hu : ∀ ξ : 𝓓(U, ℝ), ∃ w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (∀ᵐ x ∂volume,
      w x = Complex.ofReal (ξ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧ MemLogarithmicEndpoint gamma w)
    (χ : 𝓓(U, ℝ)) (η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux (3 * gamma / 4) (anchoredStream hg s) u η J)
    (D : ℝ) (hD : Tendsto (domainCommutatorIntegral (anchoredStream hg s) u (⇑χ) (⇑η) J) atTop (𝓝 D)) :
    D = 0 := by
  obtain ⟨_, _, _, _, _, _, heq, F, H, hf, hh, hsum, heInt⟩ :=
    endpoint_commutator_localize h10 hg s hUG u hu χ η hχη J hJ
  obtain ⟨C, hC⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have hlim := hD.congr' heq
  exact domain_endpoint_zero_of_commutator_series (fun x => χ (WithLp.ofLp x))
    (max C 0) (le_max_right ..) (fun x => ((hC (WithLp.ofLp x)).trans (le_max_left ..)))
    F H hf hh hsum D (hlim.congr heInt)

end SpontaneousStochasticity.Deductions.Domain
