module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
import SpontaneousStochasticity.Yaglom.Current.Pairing
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Independence of the order and cutoff in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults Domain Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology
open Set TemperedDistribution LineDeriv Filter
open scoped SchwartzMap ComplexInnerProductSpace
variable {d : ℕ} {gamma : ℝ} {G : Opens (Vec d)}

/-- Differentiating a localized potential loses one Bessel order. -/
theorem gradientBound (u : ScalarL2 (G : Set (Vec d)))
    (hsob : ∀ r : ℝ, r < 1 - gamma / 2 → ∀ ζ : 𝓓(G, ℝ),
      ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C)
    (q : ℝ) (hq : gamma / 2 < q) (ζ : 𝓓(G, ℝ)) :
    ∃ C, hasDomainGradientSobolevNormLE (-q) (fun x => ζ x * u x) C := by
  obtain ⟨_, w, p, hw, hp, _⟩ := hsob (1-q) (sub_lt_sub_left hq 1) ζ
  choose T hT using fun i : Fin d =>
    Endpoint.exists_bessel_derivative_clm (1-q) (EuclideanSpace.single (𝕜 := ℝ) i 1)
  refine ⟨_, w, fun i => T i p, hw, fun i => ?_, le_rfl⟩
  rw [show -q = 1 - q - 1 by ring]
  exact hT i p _ hp

/-- Smooth vector tests have a real pairing independent of both choices. -/
theorem smooth (hstream : StreamBounds)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    {G : Opens (Vec d)} (u : ScalarL2 (G : Set (Vec d)))
    (hsob : ∀ r : ℝ, r < 1 - gamma / 2 → ∀ ζ : 𝓓(G, ℝ),
      ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C) (ψ : 𝓓(G, EVec d)) :
    ∃ a : ℝ, ∀ q : ℝ, gamma / 2 < q → q < gamma → ∀ ζ : 𝓓(G, ℝ),
      tsupport (⇑ψ) ⊆ interior {x | ζ x = 1} →
      hasDomainFluxPairing q (anchoredStream hg s) (⇑u) (⇑ζ)
        (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) (Complex.ofReal a) := by
  have hex (q : ℝ) (h : gamma / 2 < q) (h' : q < gamma) :=
    (locality hstream hg s h h' (⇑u) (gradientBound u hsob q h)).1 ψ
  obtain ⟨q, h, h'⟩ := exists_between (show gamma / 2 < gamma by linarith [hg.1])
  obtain ⟨a, ha⟩ := hex q h h'
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨a.re, fun r hr hr' η hη => ?_⟩
  obtain ⟨b, hb⟩ := hex r hr hr'
  have he := domainFluxPairing_eq_across_cutoffs q r (anchoredStream hg s) u ζ η _
    ψ.hasCompactSupport hζ hη (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i))
    (fun x hx i => by rw [image_eq_zero_of_notMem_tsupport hx]; rfl) a b (ha ζ hζ) (hb η hη)
  rw [current_pairing_ofReal_re (psi := fun x i => ψ x i) (ha ζ hζ), he]
  exact hb η hη

private theorem current_localized_eq_across_orders {d : ℕ} {G : Opens (Vec d)}
    {q r : ℝ} {k : Vec d → Mat d} {u : Vec d → ℝ} {eta : 𝓓(G, ℝ)}
    {J J' : Fin d → 𝓢'(EVec d, ℂ)} (hJ : isLocalizedDomainFlux q k u eta J)
    (hJ' : isLocalizedDomainFlux r k u eta J') : J = J' := by
  obtain ⟨zeta, hzeta⟩ :=
    domain_exists_supported_cutoff G eta.hasCompactSupport eta.tsupport_subset
  funext i
  ext phi
  refine domainFluxPairing_eq_across_cutoffs q r k u zeta zeta (tsupport (⇑eta))
    eta.hasCompactSupport hzeta hzeta _ ?_ _ _
    (hJ.2 zeta hzeta i phi) (hJ'.2 zeta hzeta i phi)
  intro x hx l
  simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, ite_self]

/-- The localized distribution has every subcritical order. -/
theorem localized (hstream : StreamBounds)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    {G : Opens (Vec d)} (u : ScalarL2 (G : Set (Vec d)))
    (hsob : ∀ r : ℝ, r < 1 - gamma / 2 → ∀ ζ : 𝓓(G, ℝ),
      ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C)
    (eta : 𝓓(G, ℝ)) :
    let k := anchoredStream hg s
    ∃! J : Fin d → 𝓢'(EVec d, ℂ),
      (∀ q : ℝ, gamma / 2 < q → q < gamma → isLocalizedDomainFlux q k (⇑u) eta J) ∧
      ∀ s : ℝ, s < 1 - gamma / 2 → ∀ i, MemSobolev (s - 1) 2 (J i) := by
  dsimp only
  have hex (q : ℝ) (hq₀ : gamma / 2 < q) (hq₁ : q < gamma) :=
    (locality hstream hg s hq₀ hq₁ (⇑u) (gradientBound u hsob q hq₀)).2 eta
  have hgamma : gamma / 2 < gamma := by linarith only [hg.1]
  obtain ⟨q, hq₀, hq₁⟩ := exists_between hgamma
  obtain ⟨J, hJ, _⟩ := hex q hq₀ hq₁
  have hall (r : ℝ) (hr₀ : gamma / 2 < r) (hr₁ : r < gamma) :
      isLocalizedDomainFlux r (anchoredStream hg s) (⇑u) eta J := by
    obtain ⟨J', hJ', _⟩ := hex r hr₀ hr₁
    exact current_localized_eq_across_orders hJ' hJ ▸ hJ'
  refine ⟨J, ⟨hall, ?_⟩, fun J' hJ' => domain_localized_flux_unique (hJ'.1 q hq₀ hq₁) hJ⟩
  intro s hs i
  obtain ⟨r, hr₀, hr₁⟩ := exists_between (lt_min hgamma (by linarith only [hs]) :
    gamma / 2 < min gamma (1 - s))
  have hr : r < 1 - s := hr₁.trans_le (min_le_right _ _)
  have hmem : MemSobolev (-r) 2 (J i) := (hall r hr₀ (hr₁.trans_le (min_le_left _ _))).1 i
  exact hmem.mono (by linarith only [hr])

end SpontaneousStochasticity.Deductions.Pairing
