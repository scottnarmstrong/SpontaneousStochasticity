module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Deductions.EndpointRemarks.MatrixRate
import SpontaneousStochasticity.Deductions.EndpointRemarks.Pairing
import SpontaneousStochasticity.Domain.Close.EndpointFlux
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Domain.Close.RealCommutatorLocality
import SpontaneousStochasticity.Domain.EndpointDefect
import SpontaneousStochasticity.Domain.EndpointCutoffStream
import SpontaneousStochasticity.Domain.FluxUniqueness
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The rate for the commutator with the actual localized current -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open SpontaneousStochasticity.Domain
open FourierTransform Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology Matrix.Norms.Elementwise Convolution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Localizing the coefficient and potential leaves the energy test
unchanged at small radii. Its rate follows from the matrix norm estimates. -/
theorem local_commutator_rate {gamma s : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (k₀ : OmegaReg d gamma) {G U : Opens (Vec d)} (hUG : U ≤ G)
    (u : Vec d → ℝ) (hs : 1 - gamma / 2 < s) (hs' : s < 1) (hu : MemLocalSobolev s U u)
    (χ : 𝓓(U, ℝ)) (η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (J : Fin d → 𝓢'(E, ℂ))
    (hJ : isLocalizedDomainFlux (3 * gamma / 4) (anchoredStream hg k₀) u η J)
    (hpos : Commutator.Positive (d := d)) (hneg : Commutator.Negative (d := d))
    (hpl : ∀ w : Lp (α := E) ℂ 2 volume, ‖𝓕 w‖ = ‖w‖) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |domainCommutatorIntegral (anchoredStream hg k₀) u χ η J n| ≤
        C * ((2 : ℝ) ^ n) ^ (-(gamma + 2 * (s - 1))) * Real.sqrt (1 + (n : ℝ)) := by
  obtain ⟨ξ, hξ⟩ := domain_exists_supported_cutoff U χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨_, w, v, hw, hv, _⟩ := hu ξ
  let ξG : 𝓓(G, ℝ) := ⟨ξ, ξ.contDiff, ξ.hasCompactSupport, ξ.tsupport_subset.trans hUG⟩
  let κ := anchoredStream hg k₀
  let κ' : Vec d → Mat d := fun x => ξ x • κ x
  let w' : Vec d → ℝ := fun x => ξ x * u x
  let b (x : (EuclideanSpace ℝ (Fin d))) := κ' (WithLp.ofLp x)
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  obtain ⟨hκ, A, M, hA, hM, hbound, hmod⟩ :=
    domain_cutoff_stream_endpoint_modulus hg k₀ (ξ ∘ e) (ξ.contDiff.comp e.contDiff)
      (ξ.hasCompactSupport.comp_homeomorph e.toHomeomorph)
  obtain ⟨T, Q, z, hQ, C, hC, D, hD, hrate⟩ :=
    matrix_commutator_rate hg.1 (by linarith only [hg.2]) hs hs' b hκ A M hA hM hbound hmod w v hv hpos hneg hpl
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
  have hej := domain_endpoint_flux_agrees hg k₀ hθ hθg η ξG u J hJ w hw T z Q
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
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  let B₀ := max B 0
  refine ⟨B₀ * C * D, by dsimp [B₀]; positivity, heq.mono fun n hn => ?_⟩
  rw [hn, heInt n]
  obtain ⟨hF, hH, hf, hh⟩ := hrate n
  have hp := abs_integral_commutator_le (fun x : E => χ (WithLp.ofLp x)) B₀
    (le_max_right ..) (fun x => (hB (WithLp.ofLp x)).trans (le_max_left ..)) (F n) (H n) hF hH
  refine hp.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hf hh lpNorm_nonneg (by positivity))
    (le_max_right B 0)).trans_eq ?_)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : -(gamma + s - 1) * (n : ℝ) + (1 - s) * (n : ℝ) =
      (n : ℝ) * -(gamma + 2 * (s - 1)) := by ring
  calc
    _ = B₀ * C * D * ((2 : ℝ) ^ (-(gamma + s - 1) * (n : ℝ)) *
        (2 : ℝ) ^ ((1 - s) * (n : ℝ))) * Real.sqrt (1 + (n : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), he]

end SpontaneousStochasticity.Deductions.EndpointRemarks
