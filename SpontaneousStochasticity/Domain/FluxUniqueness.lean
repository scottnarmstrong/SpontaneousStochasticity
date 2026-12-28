module

public import SpontaneousStochasticity.Interfaces.Domain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Uniqueness of the Sobolev pairing and of a localized flux -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Domain
open scoped Distributions SchwartzMap ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Choose a smooth compact test that equals one on a neighborhood of the
specified compact subset. -/
theorem domain_exists_supported_cutoff (U : Opens (Vec d))
    {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ (U : Set (Vec d))) :
    ∃ ζ : 𝓓(U, ℝ), K ⊆ interior {x | ζ x = 1} := by
  obtain ⟨W, hW, hKW, hWU⟩ :=
    hK.exists_isOpen_closure_subset (U.isOpen.mem_nhdsSet.2 hKU)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Vec d)
  let V := W ∩ Metric.ball 0 r
  have hV : IsOpen V := hW.inter Metric.isOpen_ball
  have hKV : K ⊆ V := subset_inter hKW hr
  have hclV : closure V ⊆ (U : Set (Vec d)) :=
    (closure_mono inter_subset_left).trans hWU
  have hb : Bornology.IsBounded V := Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨Z, hZ, hKZ, hZV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.2 hKV)
  obtain ⟨g, hg, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure hZV
  have hgs : tsupport g = closure V := congrArg closure hs
  have hgc : HasCompactSupport g := by
    change IsCompact (tsupport g)
    rw [hgs]
    exact hb.isCompact_closure
  let ζ : 𝓓(U, ℝ) := ⟨g, hg, hgc, hgs.symm ▸ hclV⟩
  refine ⟨ζ, hKZ.trans (interior_maximal ?_ hZ)⟩
  exact fun _ hx => (hone _).1 (subset_closure hx)

private theorem domain_tempered_injective :
    Function.Injective (fun f : L² => Lp.toTemperedDistribution f) :=
  (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
    Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).toLinearMap)

/-- All representatives in the Sobolev pairing are fixed as L² classes,
so the value of the pairing is unique. -/
theorem domain_flux_pairing_value_eq {theta : ℝ} {κ : Vec d → Mat d} {u ζ : Vec d → ℝ}
    {ψ : E → Fin d → ℂ} {a b : ℂ}
    (ha : hasDomainFluxPairing theta κ u ζ ψ a) (hb : hasDomainFluxPairing theta κ u ζ ψ b) :
    a = b := by
  obtain ⟨w, D, g, T, hw, h, ha⟩ := ha
  obtain ⟨w', D', g', T', hw', h', hb⟩ := hb
  have he : w = w' := Lp.ext (EventuallyEq.trans hw (EventuallyEq.symm hw'))
  subst w'
  have hD (i : Fin d) : D i = D' i :=
    domain_tempered_injective ((h i).1.symm.trans (h' i).1)
  have hT (i : Fin d) : T i = T' i := by
    have hg : g i = g' i := Lp.ext (EventuallyEq.trans (h i).2.1 (EventuallyEq.symm (h' i).2.1))
    apply domain_tempered_injective
    dsimp only
    rw [← (h i).2.2, ← (h' i).2.2, hg]
  rw [ha, hb]
  simp only [hD, hT]

/-- At most one tempered distribution satisfies the support-controlled
flux characterization for a given cutoff. -/
theorem domain_localized_flux_unique {G : Opens (Vec d)} {theta : ℝ}
    {κ : Vec d → Mat d} {u : Vec d → ℝ} {η : 𝓓(G, ℝ)}
    {J J' : Fin d → 𝓢'(E, ℂ)} (hJ : isLocalizedDomainFlux theta κ u η J)
    (hJ' : isLocalizedDomainFlux theta κ u η J') :
    J = J' := by
  obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
  funext i
  ext φ
  exact domain_flux_pairing_value_eq (hJ.2 ζ hζ i φ) (hJ'.2 ζ hζ i φ)

end SpontaneousStochasticity.Domain
