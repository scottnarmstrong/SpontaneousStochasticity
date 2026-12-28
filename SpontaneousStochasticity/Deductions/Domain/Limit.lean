module

public import SpontaneousStochasticity.Deductions.Domain.Divergence
import Mathlib.Topology.MetricSpace.Thickening
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.CutoffL2
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Yaglom.Defect.Common

/-! # The limit of the localized commutator -/

public section

namespace SpontaneousStochasticity.Deductions.Domain

open CurrentResults Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace Yaglom
open SpontaneousStochasticity.Domain
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

private theorem domain_local_source_limit_value {G : Opens (Vec d)}
    (χ η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (u v : ScalarL2 (G : Set (Vec d))) :
    (∫ x : (EuclideanSpace ℝ (Fin d)), χ (WithLp.ofLp x) * (η (WithLp.ofLp x) * u (WithLp.ofLp x)) *
      (η (WithLp.ofLp x) * v (WithLp.ofLp x))) =
      ∫ x in (G : Set (Vec d)), χ x * u x * v x := by
  let m : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
  let F (x : Vec d) := χ x * u x * v x
  have he (x : (EuclideanSpace ℝ (Fin d))) : χ (m x) * (η (m x) * u (m x)) *
      (η (m x) * v (m x)) = F (m x) := by
    by_cases h : m x ∈ tsupport (⇑χ)
    · have hη : η (m x) = 1 := interior_subset (s := {x | η x = 1}) (hχη h)
      simp only [hη, one_mul, F]
    · have hχ : χ (m x) = 0 := image_eq_zero_of_notMem_tsupport h
      simp only [F, hχ, zero_mul]
  have hF (x : Vec d) (hx : x ∉ (G : Set (Vec d))) : F x = 0 := by
    have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun H => hx (χ.tsupport_subset H))
    simp only [F, hχ, zero_mul]
  calc
    _ = ∫ x : (EuclideanSpace ℝ (Fin d)), F (m x) := integral_congr_ae (.of_forall he)
    _ = ∫ x : Vec d, F x :=
      (PiLp.volume_preserving_ofLp (Fin d)).integral_comp m.measurableEmbedding F
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm

/-- The mollified divergence identity tested with the mollified potential
converges to the intrinsic local dissipation. -/
theorem commutator_limit (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    {L : Vec d → PathLaw d} (hb : CutoffBounds γ L) (hG : isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (huv : HasPathGeneratorValue L G u v)
    (hc : GraphCurrent γ (anchoredStream hg k) G u v)
    (θ : ℝ) (hθ₁ : γ / 2 < θ) (hθ₂ : θ < γ)
    (χ η ζ : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux θ (anchoredStream hg k) (⇑u) η J) :
    ∃ a : ℂ, hasDomainFluxPairing θ (anchoredStream hg k) (⇑u) (⇑ζ)
        (fun x i => Complex.ofReal (u (WithLp.ofLp x) * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))) a ∧
      Tendsto (domainCommutatorIntegral (anchoredStream hg k) (⇑u) (⇑χ) (⇑η) J) atTop
        (𝓝 (-(∫ x in (G : Set (Vec d)), χ x * u x * v x) - a.re)) := by
  let κ := anchoredStream hg k
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  have hθ' : θ < 1 / 2 := by linarith only [hg.2, hθ₂]
  let e : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let χE : (EuclideanSpace ℝ (Fin d)) → ℝ := χ ∘ e
  let U (x : (EuclideanSpace ℝ (Fin d))) := η (e x) * u (e x)
  let F (x : (EuclideanSpace ℝ (Fin d))) := η (e x) * v (e x)
  let O : Set (EuclideanSpace ℝ (Fin d))  := e ⁻¹' interior {x | η x = 1}
  have hχS : ContDiff ℝ (⊤ : ℕ∞) χE := χ.contDiff.comp e.contDiff
  have hχc : HasCompactSupport χE := χ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  have hχO : tsupport χE ⊆ O := by
    change closure (e.toHomeomorph ⁻¹' support (⇑χ)) ⊆ _
    rw [← e.toHomeomorph.preimage_closure (support (⇑χ))]
    exact preimage_mono hχη
  have horder : 1 - θ < 1 - γ / 2 := by linarith
  obtain ⟨B, hB, hder⟩ := derivative_bound (d := d) (1 - θ)
  have hcut (ξ : 𝓓(G, ℝ)) : ∃ C, hasDomainGradientSobolevNormLE (-θ) (fun x => ξ x * u x) C := by
    obtain ⟨C, hC, h⟩ := cutoff_bound hb hG huv (1 - θ) horder ξ
    exact ⟨B * C, by simpa only [show 1 - θ - 1 = -θ by ring] using hder _ C hC h⟩
  obtain ⟨_, w, D, hw, hD, _⟩ := hcut ζ
  obtain ⟨_, _, hV⟩ := cutoff_bound hb hG huv (1 - θ) horder η
  obtain ⟨U₀, b, hv, hBessel, _⟩ := hV
  obtain ⟨p, hp, _⟩ := domain_lower_bessel_gradient (show θ ≤ 1 - θ by linarith only [hθ']) hBessel
  obtain ⟨M, hM⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  obtain ⟨T, _, hT⟩ := domain_cutoff_l2 G.isOpen.measurableSet (⇑η) η.continuous
    (subset_closure.trans η.tsupport_subset) (max M 0) (le_max_right ..)
    (fun x => (hM x).trans (le_max_left ..))
  let g := T v
  have hgF := hT v
  obtain ⟨a, ha, halim⟩ := domain_mollified_cross_tendsto hg k hθ hθ₂ χ η ζ hχη hηζ u J hJ
    w D hw hD U₀ p hv hp
  refine ⟨a, ha, ?_⟩
  have hsrc := domain_mollified_source_tendsto hθ (hθ'.trans (by norm_num)) χE U F hχS hχc U₀ g p hv hgF hp
  have hvsrc := domain_local_source_limit_value χ η hχη u v
  rw [show (∫ x, χE x * U x * F x) = _ from hvsrc] at hsrc
  have hlim := hsrc.neg.sub halim
  refine hlim.congr' ?_
  obtain ⟨δ, hδ, hbuf⟩ := hχc.isCompact.exists_cthickening_subset_open
    (isOpen_interior.preimage e.continuous) hχO
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  have hO : Metric.cthickening ((2 : ℝ)⁻¹ ^ n) (tsupport χE) ⊆ O :=
    (Metric.cthickening_mono hn.le (tsupport χE)).trans hbuf
  have hJ' (i : Fin d) : ∃ z : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 z := hJ.1 i
  choose z hz using hJ'
  have hb :=
    domain_mollified_energy_balance n (κ ∘ e)
      (fun x => Resolvent.killed_anchoredStream_skew hg k (e x)) χE (dyadicSmooth n U) F
      hχS hχc (contDiff_dyadicSmooth_of_locallyIntegrable n (domain_real_density_locallyIntegrable U₀ U hv))
      J z hz g hgF O
      (localized_divergence hc θ hθ₁ hθ₂ hcut η ζ hηζ J hJ) hO
  have hdχ (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : fderiv ℝ χE x (EuclideanSpace.single (𝕜 := ℝ) i 1) =
      fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i) := domain_fourier_cutoff_fderiv χ x i
  dsimp only at hb
  simp only [hdχ] at hb
  exact hb.symm

/-- The limit equals the unique dissipation value of Lemma 10.9. -/
theorem commutator_tendsto_dissipation (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    {L : Vec d → PathLaw d} (hb : CutoffBounds γ L) (hG : isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (huv : HasPathGeneratorValue L G u v)
    (hc : GraphCurrent γ (anchoredStream hg k) G u v)
    (χ η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (q : ℝ) (hq : γ / 2 < q) (hq' : q < γ)
    (J : Fin d → 𝓢'(EVec d, ℂ)) (hJ : isLocalizedDomainFlux q (anchoredStream hg k) (⇑u) η J)
    (D : ℝ) (hD : ∀ D', IsLocalDissipation γ (anchoredStream hg k) u v χ D' → D' = D) :
    Tendsto (domainCommutatorIntegral (anchoredStream hg k) (⇑u) (⇑χ) (⇑η) J) atTop (𝓝 D) := by
  obtain ⟨ζ, hηζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  obtain ⟨a, ha, hlim⟩ := commutator_limit hg k hb hG huv hc q hq hq' χ η ζ hχη hηζ J hJ
  have hdiss : IsLocalDissipation γ (anchoredStream hg k) u v χ
      (-(∫ x in (G : Set (Vec d)), χ x * u x * v x) - a.re) :=
    ⟨defect_source_integrable χ u v, a.re,
      ⟨q, ζ, hq, hq', hχη.trans ((defect_one_interior_subset_tsupport η).trans hηζ),
        fun x hx => defect_windowGrad_zero χ (⇑u) hx, a, flux_pairing_iff.mpr ha, rfl⟩, rfl⟩
  rwa [hD _ hdiss] at hlim

end SpontaneousStochasticity.Deductions.Domain
