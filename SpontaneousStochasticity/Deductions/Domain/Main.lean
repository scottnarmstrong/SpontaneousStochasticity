module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.Domain.Limit
public import SpontaneousStochasticity.Deductions.Domain.Endpoint
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.DomainTheorem.Assembly

/-! # The subcritical and endpoint regularity of the generator domain -/

public section

namespace SpontaneousStochasticity.Deductions.Domain

open Algsuperdiff.Frozen.Assumptions
open CurrentResults Endpoint Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open Interfaces.Domain Interfaces.Killedgraph
open SpontaneousStochasticity.Domain
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

private theorem graph_value {L : Vec d → PathLaw d}
    {f u : ScalarL2 (G : Set (Vec d))} (h : isKilledGraphResolvent L G 1 f u) :
    HasPathGeneratorValue L G u (u - f) := by
  simpa only [isKilledGraphResolvent, one_smul] using h

/-- Current locality in Proposition 2.16 follows from the common pairings
and the uniqueness of each localized current in Lemma 10.9. -/
theorem domainFluxLocality (h : localDissipationStmt) : domainFluxLocalityStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨g, hev⟩ := h d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro γ hg₀ P hP
  dsimp only
  intro A hAreg L hL
  obtain ⟨B, hBA, hsign, hm, hp, hB⟩ := hev γ hg₀ P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj G hG f u hu q hq hq' => ?_⟩
  have hc := (((hB ⟨j, hBA hj⟩ hj).1.1 G hG u (u - f) (graph_value hu)).2.1)
  refine ⟨?_, ?_⟩
  · intro ψ
    obtain ⟨a, ha⟩ := hc.1 ψ
    exact ⟨Complex.ofReal a, fun ζ hζ => flux_pairing_iff.mp (ha q hq hq' ζ hζ)⟩
  · intro η
    obtain ⟨J, hJ, _⟩ := hc.2.1 η
    exact ⟨J, hJ.1 q hq hq', fun J' hJ' => domain_localized_flux_unique hJ' (hJ.1 q hq hq')⟩

/-- Proposition 2.16. Distributional divergence and subcritical gradient bounds. -/
theorem domainI (h : localDissipationStmt) : domainIStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨g, hev⟩ := h d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro γ hg₀ P hP
  dsimp only
  intro A hAreg L hL
  obtain ⟨B, hBA, hsign, hm, hp, hB⟩ := hev γ hg₀ P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj => ?_⟩
  obtain ⟨⟨hfacts, hcube⟩, hcut, _⟩ := hB ⟨j, hBA hj⟩ hj
  refine ⟨?_, ?_, ?_⟩
  · intro G hG f u hu q hq hq' φ ζ hφζ
    have hc := (hfacts G hG u (u - f) (graph_value hu)).2.1
    have he : (∫ x in (G : Set (Vec d)), (u - f) x * φ x) =
        ∫ x in (G : Set (Vec d)), (u x - f x) * φ x :=
      integral_congr_ae ((Lp.coeFn_sub u f).mono fun x hx => congrArg (· * φ x) hx)
    simpa only [he] using graph_divergence hc q hq hq' φ ζ hφζ
  · intro s hs ζ
    obtain ⟨C, hC, hbound⟩ := hcut s hs 1 zero_lt_one
    obtain ⟨D, hD, hder⟩ := derivative_bound (d := d) s
    obtain ⟨ρ, a, b, hρ, ha, hb, hsup, hval, hgrad⟩ := cutoff_parameters ζ
    refine ⟨D * (C * ρ ^ (1 : ℝ) * (a + b)), by positivity, ?_⟩
    intro G hG hζ f u hu
    let ζG : 𝓓(G, ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, hζ⟩
    have H := hbound G hG u (u - f) (graph_value hu) ρ hρ ζG hsup a b hval hgrad
    rw [sub_sub_cancel] at H
    have he (x : Vec d) : ζG x = ζ x := rfl
    simpa only [he, mul_assoc] using hder _ _ (by positivity) H
  · intro M s hs
    obtain ⟨C, hC, hbound⟩ := hcube s hs M
    obtain ⟨D, hD, hder⟩ := derivative_bound (d := d) s
    refine ⟨D * C, mul_nonneg hD hC, ?_⟩
    intro f u hu
    have H := hbound u (u - f) (graph_value hu)
    rw [sub_sub_cancel] at H
    simpa only [mul_assoc] using hder _ _ (by positivity) H

/-- Proposition 2.16. The commutator limit is the local dissipation. At the critical exponent the
series of Lemma 10.8 forces this limit to be zero, and vanishing of the dissipation implies a zero
gradient. -/
theorem domainIi (h : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum)) : domainIiStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨g, hev⟩ := h d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro γ hg₀ P hP
  dsimp only
  intro A hAreg L hL
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hg₀.1, hg₀.2.trans g.2.2⟩
  obtain ⟨B, hBA, hsign, hm, hp, hB⟩ := hev γ hg₀ P hP A hAreg L hL
  refine ⟨B, hBA, hsign, hm, hp, fun j hj G hG f u hu U hUG => ?_⟩
  let k : A := ⟨j, hBA hj⟩
  let r : OmegaReg d γ := ⟨j, hAreg k.2⟩
  let v := u - f
  have huv : HasPathGeneratorValue (L k) G u v := graph_value hu
  obtain ⟨⟨hfacts, _⟩, hcut, _⟩ := hB k hj
  obtain ⟨_, hc, hrigid, hdiss⟩ := hfacts G hG u v huv
  let q := 3 * γ / 4
  have hq : γ / 2 < q := by dsimp [q]; linarith only [hg.1]
  have hq' : q < γ := by dsimp [q]; linarith only [hg.1]
  refine ⟨?_, ?_⟩
  · intro hmem χ _ η hχη J hJ
    let χG : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
    obtain ⟨D, _, huD, _⟩ := hdiss χG
    have hlim := commutator_tendsto_dissipation hg r hcut hG huv hc χG η hχη q hq hq' J hJ D huD
    have hzero := endpoint_commutator_zero h10 hg r hUG (⇑u)
      (fun ξ => Endpoint.MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint hmem ξ) χ η hχη J hJ D hlim
    rwa [hzero] at hlim
  · intro hvan ψ
    refine (hrigid U hUG (fun χ hχ hnon => ?_) ψ).2
    let χU : 𝓓(U, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩
    obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G χ.hasCompactSupport.isCompact χ.tsupport_subset
    obtain ⟨J, hJ, _⟩ := hc.2.1 η
    have hJq := hJ.1 q hq hq'
    obtain ⟨D, hD, huD, _⟩ := hdiss χ
    have hlim := commutator_tendsto_dissipation hg r hcut hG huv hc χ η hη q hq hq' J hJq D huD
    have hz := hvan χU hnon η hη J hJq
    have he : D = 0 := tendsto_nhds_unique hlim hz
    rwa [he] at hD

/-- Both clauses of Proposition 2.16. -/
theorem domain_proposition (h : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum)) :
    domainIStmt ∧ domainIiStmt :=
  ⟨domainI h, domainIi h h10⟩

/-- Theorem 1.8. The local bounds and rigidity imply the asserted
connected-component and zero-extension regularity of the generator domain. -/
theorem generatorDomainRegularity (h : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ _hBA : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let critical := 1 - gamma / 2
          let IsDomain := fun G : Opens (Vec d) => G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M
          (∀ s : ℝ, s < critical → ∀ zeta : 𝓓((⊤ : Opens (Vec d)), ℝ),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Opens (Vec d), IsDomain G →
              tsupport (⇑zeta) ⊆ (G : Set (Vec d)) →
              ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
                HasPathGeneratorValue (L k) G u v →
                HasSobolevNormLE s (fun x => zeta x * u x) (C * (‖u‖ + ‖v‖))) ∧
          (∀ (M : ℕ+) (s : ℝ), s < critical →
            let G := triadicCube d M
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              HasSobolevNormLE s ((G : Set (Vec d)).indicator (⇑u)) (C * (‖u‖ + ‖v‖))) ∧
          ∀ G : Opens (Vec d), IsDomain G →
            ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              (∀ U : Opens (Vec d), U ≤ G → IsConnected (U : Set (Vec d)) →
                let IsConstant := ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a
                (MemLocalSobolev critical U (⇑u) ↔ IsConstant) ∧
                  (IsConstant → ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0)) ∧
              (MemLocalSobolev critical G (⇑u) ↔ u = 0) ∧
              (MemLocalSobolev 1 G (⇑u) → u = 0) ∧
              ((∃ f : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (G : Set (Vec d)) ∧
                ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = f x) → u = 0) :=
  DomainTheorem.generatorDomainRegularity_cond (domainFluxLocality h) (domainI h) (domainIi h h10) d hd cstar hcstar

end SpontaneousStochasticity.Deductions.Domain
