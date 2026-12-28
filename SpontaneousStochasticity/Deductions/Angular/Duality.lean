module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Deductions.Angular.RealCurrent
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.FluxContinuity
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Locality of the current's Bessel pairing -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Domain Filter Homogenization Interfaces.Domain LineDeriv MeasureTheory
  TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {G : Opens (Vec d)}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

private theorem current_eval {q : ℝ} {J : 𝓢'(E, ℂ)} {a : L²}
    (ha : besselPotential E ℂ (-q) J = ι₂ a) (hr : ∀ᵐ x ∂volume, (a x).im = 0)
    (φ : 𝓢(E, ℂ)) :
    J φ = inner ℂ a ((weightedTest q φ).toLp 2 volume) := by
  let c := Complex.conjCLE.toContinuousLinearMap.compLp a
  have hc : c = a := by
    apply Lp.ext
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp a, hr] with x hx hy
    change c x = (starRingEnd ℂ) (a x) at hx
    rw [hx, Complex.conj_eq_iff_im.mpr hy]
  have hJ : J = besselPotential E ℂ q (Lp.toTemperedDistribution a) :=
    ((besselPotential_neg_apply_eq_iff q _ _).mp ha).symm
  rw [hJ, ← hc, domain_bessel_conj_lp_eval, hc]
  rfl

private theorem weighted_dense (q : ℝ) (B : L²) :
    ∃ φ : ℕ → 𝓢(E, ℂ), Tendsto (fun n => (weightedTest q (φ n)).toLp 2 volume)
      atTop (𝓝 B) := by
  have hd : DenseRange (fun φ : 𝓢(E, ℂ) => φ.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp (hd B)
  choose φ hφ using hb
  refine ⟨fun n => weightedTest (-q) (φ n), hlim.congr fun n => ?_⟩
  rw [weightedTest_cancel]
  exact (hφ n).symm

/-- On tests supported where the cutoff is one, the Bessel pairing is the
intrinsic current pairing of the graph. -/
theorem localized_pair {γ q : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (hq₀ : γ / 2 < q) (hq₁ : q < γ) (hd : 2 ≤ d) {u : ScalarL2 (G : Set (Vec d))}
    {η : 𝓓(G, ℝ)} {J : Fin d → 𝓢'(E, ℂ)}
    (hJ : isLocalizedDomainFlux q (anchoredStream hg k) (⇑u) η J)
    {a : CurrentImage d} (ha : RepresentsCurrent (1 - q) J a)
    {K : Set (Vec d)} (hK : K ⊆ interior {x | η x = 1})
    {ψ : Vec d → Vec d} (hψ : ∀ x ∉ K, ψ x = 0) {z : ℝ}
    (hz : DualValue (1 - q) a ψ z) :
    IsCurrentPair γ (anchoredStream hg k) u K ψ z := by
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  have hKη : K ⊆ tsupport (⇑η) := by
    intro x hx
    apply subset_tsupport _
    change η x ≠ 0
    rw [show η x = 1 from interior_subset (s := {x | η x = 1}) (hK hx)]
    exact one_ne_zero
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨w, D, _, _, hw, hD, _⟩ := hJ.2 ζ hζ i₀ 0
  obtain ⟨b, B, hB, hz⟩ := hz
  have hq : 0 < q := (half_pos hg.1).trans hq₀
  have hBb (i : Fin d) : besselPotential E ℂ q (ι₂ (b i)) = ι₂ (B i) := by
    simpa only [sub_sub_cancel, Lp.toTemperedDistributionCLM_apply] using (hB i).2
  choose φ hφ using fun i => weighted_dense q (B i)
  let p (n : ℕ) (i : Fin d) := (φ i n).toLp 2 volume
  let V (n : ℕ) (i : Fin d) := (weightedTest q (φ i n)).toLp 2 volume
  obtain ⟨c, hc, hlim⟩ :=
    domain_localized_flux_pairings_tendsto hg k hq hq₁ η ζ hζ (⇑u) J hJ w D hw
      (fun i => (hD i).1) (fun n i => φ i n) p V
      (fun n i => (φ i n).coeFn_toLp 2 volume)
      (fun n i => weightedTest_image q (φ i n)) b B hφ hBb
      (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) (fun i => (hB i).1) (by
        intro x i hx
        have hxK : WithLp.ofLp x ∈ K := by
          by_contra hn
          exact hx (by simp [hψ _ hn])
        exact interior_subset (s := {x | η x = 1}) (hK hxK))
  have he (n : ℕ) (i : Fin d) : J i (φ i n) = inner ℂ (a i) (V n i) := by
    apply current_eval _ (ha i).2
    simpa only [show 1 - q - 1 = -q by ring, Lp.toTemperedDistributionCLM_apply] using (ha i).1
  have hlim' : Tendsto (fun n => ∑ i, J i (φ i n)) atTop
      (𝓝 (∑ i, inner ℂ (a i) (B i))) := by
    simp only [he]
    exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.inner (hφ i))
  refine ⟨q, ζ, hq₀, hq₁, hKη.trans hζ, hψ, c, hc, ?_⟩
  rw [tendsto_nhds_unique hlim hlim', hz]

/-- A smooth compact scalar test has a Bessel representative for each of
its derivatives, at every order needed in the window-source equation. -/
theorem smooth_test_dual {q : ℝ} {a : CurrentImage d} (φ : 𝓓(G, ℝ)) :
    ∃ z, DualValue (1 - q) a (fun x i => fderiv ℝ (⇑φ) x (basisVec i)) z := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f (i : Fin d) := fun x : E => Complex.ofReal (fderiv ℝ (⇑φ) (e x) (basisVec i))
  have hs (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (f i) :=
    Complex.ofRealCLM.contDiff.comp
      (((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).comp e.contDiff)
  have hc (i : Fin d) : HasCompactSupport (f i) := by
    have hc₀ : HasCompactSupport (fun x : E => fderiv ℝ (⇑φ) (e x) (basisVec i)) :=
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i)).comp_homeomorph e.toHomeomorph
    exact hc₀.comp_left Complex.ofReal_zero
  let φ' (i : Fin d) := (hc i).toSchwartzMap (hs i)
  let B (i : Fin d) := (weightedTest q (φ' i)).toLp 2 volume
  refine ⟨(∑ i, inner ℂ (a i) (B i)).re, fun i => (φ' i).toLp 2 volume, B,
    fun i => ⟨(φ' i).coeFn_toLp 2 volume, ?_⟩, rfl⟩
  simpa only [sub_sub_cancel, Lp.toTemperedDistributionCLM_apply, B] using weightedTest_image q (φ' i)

end SpontaneousStochasticity.Deductions.Angular
