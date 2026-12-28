module

public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.AdjointMollification
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.FluxContinuity
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Domain.Close.SmoothMultiplier

/-! # The two limits on the right of the mollified energy balance -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal Convolution SchwartzMap Topology

variable {d : ℕ}

/-- A real density with a complex L² representative is locally integrable. -/
theorem domain_real_density_locallyIntegrable (u : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (f : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hu : (u : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (f x)) :
    LocallyIntegrable f volume := by
  have H := Complex.reCLM.comp_memLp' (Lp.memLp u)
  have he : Complex.reCLM ∘ (⇑u) =ᵐ[volume] f := hu.mono fun x hx => by
    change (u x).re = f x
    rw [hx, Complex.ofReal_re]
  exact ((MemLp.ae_eq he H).locallyIntegrable (by norm_num))

/-- The L² mollifications inherit the pointwise real representative
of the source after smoothing. -/
private theorem domain_mollified_real_repr (n : ℕ) {u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : (u : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (f x))
    (hv : (v : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] dyadicSmooth n u) :
    (v : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (dyadicSmooth n f x) := by
  refine hv.trans (.of_forall fun x => ?_)
  change dyadicSmooth n u x = Complex.ofReal (dyadicSmooth n f x)
  rw [← domain_ofReal_dyadic_smooth]
  exact congrFun (convolution_congr _ EventuallyEq.rfl hu) x

/-- Coordinate derivatives agree on the Euclidean Fourier and physical
carriers after transporting the cutoff. -/
theorem domain_fourier_cutoff_fderiv {G : Opens (Vec d)} (χ : 𝓓(G, ℝ)) (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin d)) => χ (WithLp.ofLp y)) x (EuclideanSpace.single (𝕜 := ℝ) i 1) =
      fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i) := by
  let k : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  have H := (χ.contDiff.differentiable (by simp) (k x)).hasFDerivAt.comp x k.hasFDerivAt
  change fderiv ℝ (χ ∘ k) x (EuclideanSpace.single (𝕜 := ℝ) i 1) = _
  rw [H.fderiv]
  rfl

/-- The mollified source term converges by strong L² convergence and
bounded multiplication by the cutoff. -/
theorem domain_mollified_source_tendsto {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (χ f g : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (u v p : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hu : (u : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (f x))
    (hv : (v : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (g x))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 u) = Lp.toTemperedDistributionCLM ℂ volume 2 p) :
    Tendsto (fun n => ∫ x, χ x * dyadicSmooth n f x * dyadicSmooth n g x) atTop
      (𝓝 (∫ x, χ x * f x * g x)) := by
  obtain ⟨U, P, hU, hP, hlim⟩ := domain_exists_mollify_tendsto_bessel θ u p hp
  have hz : besselPotential _ ℂ 0 (Lp.toTemperedDistributionCLM ℂ volume 2 v) = Lp.toTemperedDistributionCLM ℂ volume 2 v := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
  obtain ⟨V, Q, hV, hQ, hVlim⟩ := domain_exists_mollify_tendsto_bessel 0 v v hz
  have hVV (n : ℕ) : V n = Q n := by
    have H := hQ n
    rw [besselPotential_zero, ContinuousLinearMap.id_apply] at H
    exact (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2)).toLinearMap) H
  have hvl : Tendsto V atTop (𝓝 v) := hVlim.congr fun n => (hVV n).symm
  obtain ⟨T, hT⟩ := domain_smooth_bessel_multiplier hθ hθ' χ hχ hχc
  choose S hS hSB using fun n => hT (U n) (P n) (hP n)
  obtain ⟨s, hs, hsB⟩ := hT u p hp
  have hSlimit := domain_bessel_density_tendsto hθ.le S (fun n => T (P n)) s (T p)
    hSB hsB ((T.continuous.tendsto p).comp hlim)
  have hI (p q : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (f g : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (hp : (p : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (χ x * f x))
      (hq : (q : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (g x)) :
      ⟪p, q⟫ = Complex.ofReal (∫ x, χ x * f x * g x) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hp, hq] with x hx hx'
    change inner ℂ (p x) (q x) = _
    rw [hx, hx', RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm (g x)]
  have he (n : ℕ) :=
    hI (S n) (V n) _ _
      (by filter_upwards [hS n, domain_mollified_real_repr n hu (hU n)] with x hx hy
          rw [hx, hy, Complex.real_smul, ← Complex.ofReal_mul])
      (domain_mollified_real_repr n hv (hV n))
  have he₀ := hI s v f g
    (by filter_upwards [hs, hu] with x hx hy
        rw [hx, hy, Complex.real_smul, ← Complex.ofReal_mul]) hv
  have H : Tendsto (fun n => ⟪S n, V n⟫) atTop (𝓝 ⟪s, v⟫) := hSlimit.inner hvl
  have H' := (Complex.continuous_re.tendsto _).comp H
  change Tendsto (fun n => (⟪S n, V n⟫ : ℂ).re) atTop (𝓝 (⟪s, v⟫ : ℂ).re) at H'
  simpa only [he, he₀, Complex.ofReal_re] using H'

/-- The cutoff cross term has the same Sobolev pairing limit as the
cross term in the viscous energy balance. -/
theorem domain_mollified_cross_tendsto {gamma θ : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) (hθ : 0 < θ) (hθg : θ < gamma) {G : Opens (Vec d)}
    (χ η ζ : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    (u : Vec d → ℝ) (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux θ (anchoredStream hg s) u η J)
    (w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (D : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hw : ∀ᵐ x ∂volume, w x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hD : ∀ j, besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1) (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (D j))
    (v p : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hv : ∀ᵐ x ∂volume, v x = Complex.ofReal (η (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 v) = Lp.toTemperedDistributionCLM ℂ volume 2 p) :
    let f (x : (EuclideanSpace ℝ (Fin d))) := η (WithLp.ofLp x) * u (WithLp.ofLp x)
    ∃ a : ℂ, hasDomainFluxPairing θ (anchoredStream hg s) u (⇑ζ)
        (fun x i => Complex.ofReal (u (WithLp.ofLp x) * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))) a ∧
      Tendsto (fun n => ∫ x : (EuclideanSpace ℝ (Fin d)), vecDot (fun i => (dyadicSmoothDistribution n (J i) x).re)
        (fun i => dyadicSmooth n f x * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))) atTop (𝓝 a.re) := by
  intro f
  let χE (x : (EuclideanSpace ℝ (Fin d))) := χ (WithLp.ofLp x)
  let k : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  have hc : ContDiff ℝ (⊤ : ℕ∞) χE := χ.contDiff.comp k.contDiff
  have hcc : HasCompactSupport χE := χ.hasCompactSupport.comp_homeomorph k.toHomeomorph
  let b (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := fderiv ℝ χE x (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have hb (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (b i) := (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have hbc (i : Fin d) : HasCompactSupport (b i) := hcc.fderiv_apply ℝ (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have hθ' : θ < 1 := by linarith only [hθg, hg.2]
  choose T hT using fun i => domain_smooth_bessel_multiplier hθ hθ' (b i) (hb i) (hbc i)
  obtain ⟨U, P, hU, hP, hlim⟩ := domain_exists_mollify_tendsto_bessel θ v p hp
  have hfl : LocallyIntegrable f volume := domain_real_density_locallyIntegrable v f hv
  let F (n : ℕ) (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := dyadicSmooth n f x * b i x
  have hF (n : ℕ) (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F n i) :=
    (contDiff_dyadicSmooth_of_locallyIntegrable n hfl).mul (hb i)
  have hFc (n : ℕ) (i : Fin d) : HasCompactSupport (F n i) := (hbc i).mul_left
  let φ (n : ℕ) (i : Fin d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    ((hFc n i).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hF n i))
  choose V hV hVP using fun n i => hT i (U n) (P n) (hP n)
  choose V₀ hV₀ hV₀P using fun i => hT i v p hp
  have hrep (n : ℕ) (i : Fin d) : (V n i : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] φ n i := by
    filter_upwards [hV n i, domain_mollified_real_repr n hv (hU n)] with x hx hy
    rw [hx, hy, Complex.real_smul, ← Complex.ofReal_mul, mul_comm]
    rfl
  choose V' P' hV' hP' hlim' using fun i => domain_adjoint_smooth_vary_bessel θ
    (fun n => V n i) (fun n => T i (P n)) (T i p) (fun n => hVP n i)
    (((T i).continuous.tendsto p).comp hlim)
  let ψ (n : ℕ) (i : Fin d) := SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) (φ n i)
  have hψ (n : ℕ) (i : Fin d) : (V' i n : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] ψ n i := by
    refine (hV' i n).trans (.of_forall fun x => ?_)
    rw [show ψ n i x = _ from domain_schwartz_conv_adjoint n (φ n i) (F n i) (fun _ => rfl) x,
      domain_adjoint_dyadic_smooth, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hrep n i] with y hy
    change dyadicMollifier n (y - x) • V n i y = _
    rw [hy, Complex.real_smul]
    exact (Complex.ofReal_mul _ _).symm
  let Q (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) := Complex.ofReal
    (u (WithLp.ofLp x) * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))
  have hQη (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) (hx : Q x i ≠ 0) : η (WithLp.ofLp x) = 1 := by
    have ht : WithLp.ofLp x ∈ tsupport (⇑χ) := by
      by_contra ht
      apply hx
      simp only [Q, fderiv_of_notMem_tsupport ℝ ht, zero_apply, mul_zero, Complex.ofReal_zero]
    exact interior_subset (s := {x | η x = 1}) (hχη ht)
  have hQ (i : Fin d) : (V₀ i : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Q x i := by
    filter_upwards [hV₀ i, hv] with x hx hx'
    rw [hx, hx', Complex.real_smul, ← Complex.ofReal_mul]
    change Complex.ofReal (fderiv ℝ χE x (EuclideanSpace.single (𝕜 := ℝ) i 1) * (η (WithLp.ofLp x) * u (WithLp.ofLp x))) = Q x i
    rw [domain_fourier_cutoff_fderiv χ]
    by_cases h : WithLp.ofLp x ∈ tsupport (⇑χ)
    · have hη : η (WithLp.ofLp x) = 1 := interior_subset (s := {x | η x = 1}) (hχη h)
      rw [hη, one_mul, mul_comm]
    · simp only [Q, fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero, zero_mul]
  obtain ⟨a, ha, halim⟩ := domain_localized_flux_pairings_tendsto hg s hθ hθg η ζ hηζ u J hJ
    w D hw hD ψ (fun n i => V' i n) (fun n i => P' i n) hψ (fun n i => hP' i n)
    V₀ (fun i => T i p) hlim' hV₀P Q hQ hQη
  refine ⟨a, ha, ?_⟩
  have he (n : ℕ) (i : Fin d) :
      Integrable (fun x => F n i x * (dyadicSmoothDistribution n (J i) x).re) volume ∧
        (∫ x, F n i x * (dyadicSmoothDistribution n (J i) x).re) = (J i (ψ n i)).re :=
    domain_mollified_dist_real_pairing n (hJ.1 i).choose_spec (φ n i) (F n i) (fun _ => rfl)
  have ht := (Complex.continuous_re.tendsto _).comp halim
  refine ht.congr (fun n => ?_)
  change (∑ i, J i (ψ n i)).re = _
  rw [Complex.re_sum]
  simp_rw [← fun i => (he n i).2]
  rw [← integral_finsetSum _ (fun i _ => (he n i).1)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (F n i x)]
  change _ * (dyadicSmooth n f x * fderiv ℝ χE x (EuclideanSpace.single (𝕜 := ℝ) i 1)) = _
  rw [domain_fourier_cutoff_fderiv χ]

end SpontaneousStochasticity.Domain
