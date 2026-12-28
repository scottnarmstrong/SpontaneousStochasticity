module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.DomainTheorem.ConnectedConstancy
import SpontaneousStochasticity.DomainTheorem.FaceCrossing
import SpontaneousStochasticity.DomainTheorem.LocalFlux
import SpontaneousStochasticity.DomainTheorem.LocalSobolev
import SpontaneousStochasticity.DomainTheorem.Subcritical
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Combining the domain estimates on a common event -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory TopologicalSpace
open Interfaces.Domain DomainTheorem
open scoped Distributions

private theorem domain_triadicCube_connected (d : ℕ) (M : ℕ+) :
    IsConnected (triadicCube d M : Set (Vec d)) := by
  change IsConnected (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))
  rw [Classical.openCube_eq_supBall _ (by positivity)]
  exact (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self (by positivity)⟩

/-- The localization, subcritical estimates and endpoint rigidity combine on a common full-measure event. -/
theorem generatorDomainRegularity_cond
    (h_flux : domainFluxLocalityStmt) (h_i : domainIStmt) (h_ii : domainIiStmt)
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
                ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = f x) → u = 0) := by
  obtain ⟨gFlux, hFlux⟩ := h_flux d hd cstar hcstar
  obtain ⟨gI, hI⟩ := h_i d hd cstar hcstar
  obtain ⟨gII, hII⟩ := h_ii d hd cstar hcstar
  let g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32} :=
    ⟨min gFlux.1 (min gI.1 gII.1),
      lt_min gFlux.2.1 (lt_min gI.2.1 gII.2.1), (min_le_left _ _).trans gFlux.2.2⟩
  refine ⟨g, ?_⟩
  intro gamma hgamma P hP
  dsimp only
  intro viscous hvis A hAreg L hL
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans g.2.2⟩
  have he : viscous = Viscous.livePathLawFor hd hg := by
    funext j nu
    exact Viscous.isViscousPathFamily_unique hd (hvis j nu)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu)
  have hc : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L := he ▸ hL
  have hgFlux := hgamma.2.trans (min_le_left gFlux.1 (min gI.1 gII.1))
  have hgI := hgamma.2.trans ((min_le_right gFlux.1 _).trans (min_le_left gI.1 gII.1))
  have hgII := hgamma.2.trans ((min_le_right gFlux.1 _).trans (min_le_right gI.1 gII.1))
  obtain ⟨BF, hBFA, hBFsign, hBFmeas, hBFprob, hBF⟩ :=
    hFlux gamma ⟨hgamma.1, hgFlux⟩ P hP A hAreg L hc
  obtain ⟨BI, hBIA, hBIsign, hBImeas, hBIprob, hBI⟩ :=
    hI gamma ⟨hgamma.1, hgI⟩ P hP A hAreg L hc
  obtain ⟨BII, hBIIA, hBIIsign, hBIImeas, hBIIprob, hBII⟩ :=
    hII gamma ⟨hgamma.1, hgII⟩ P hP A hAreg L hc
  let B := BF ∩ (BI ∩ BII)
  have hBsign : SignInvariant B := fun j =>
    and_congr (hBFsign j) (and_congr (hBIsign j) (hBIIsign j))
  have hBmeas : MeasurableSet B := hBFmeas.inter (hBImeas.inter hBIImeas)
  have hBprob : P.toMeasure B = 1 := by
    apply (mem_ae_iff_prob_eq_one hBmeas).1
    exact Filter.inter_mem ((mem_ae_iff_prob_eq_one hBFmeas).2 hBFprob)
      (Filter.inter_mem ((mem_ae_iff_prob_eq_one hBImeas).2 hBIprob)
        ((mem_ae_iff_prob_eq_one hBIImeas).2 hBIIprob))
  refine ⟨B, fun _ hj => hBFA hj.1, hBsign, hBmeas, hBprob, ?_⟩
  intro j hj k hk
  have hkB : k.1 ∈ B := hk.elim (fun h => h ▸ hj) (fun h => h ▸ (hBsign j).2 hj)
  have hF := hBF k.1 hkB.1
  obtain ⟨hDiv, hCut, hCube⟩ := hBI k.1 hkB.2.1
  have hEndpoint := hBII k.1 hkB.2.2
  have hCrit : 1 - gamma / 2 < 1 := by linarith only [hg.1]
  have hSub : ∀ (M : ℕ+) (s : ℝ), s < 1 - gamma / 2 →
      let G := triadicCube d M
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
        HasPathGeneratorValue (L k) G u v →
        HasSobolevNormLE s ((G : Set (Vec d)).indicator (⇑u)) (C * (‖u‖ + ‖v‖)) := by
    intro M s hs
    obtain ⟨C, hC, hgrad⟩ := hCube M s hs
    refine ⟨1 + C, by positivity, fun u v huv => ?_⟩
    exact domain_subcritical_zero_extension (hs.le.trans hCrit.le) hC
      (hgrad (u - v) u (domain_unit_resolvent huv).1)
  refine ⟨?_, hSub, ?_⟩
  · intro s hs zeta
    obtain ⟨C, hC, hgrad⟩ := hCut s hs zeta
    obtain ⟨K, hK, hbound⟩ := domain_subcritical_cutoff (hs.le.trans hCrit.le) zeta hC
    exact ⟨K, hK, fun G hG hz u v huv =>
      hbound G hz u v (hgrad G hG hz (u - v) u (domain_unit_resolvent huv).1)⟩
  · intro G hG u v huv
    have hr := (domain_unit_resolvent huv).1
    have htheta₁ : gamma / 2 < 3 * gamma / 4 := by linarith only [hg.1]
    have htheta₂ : 3 * gamma / 4 < gamma := by linarith only [hg.1]
    have hLocal (U : Opens (Vec d)) (hUG : U ≤ G) (hU : IsConnected (U : Set (Vec d))) :
        let IsConstant := ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a
        (MemLocalSobolev (1 - gamma / 2) U (⇑u) ↔ IsConstant) ∧
          (IsConstant → ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨hVan, hRigidity⟩ := hEndpoint G hG (u - v) u hr U hUG
        apply domain_ae_const_of_zero_distributional_gradient hU (⇑u)
          ((Lp.memLp u).mono_measure (Measure.restrict_mono hUG le_rfl))
        apply hRigidity
        intro chi hchi eta heta J hJ
        obtain ⟨J₀, hJ₀, hUnique⟩ := (hF G hG (u - v) u hr (3 * gamma / 4) htheta₁ htheta₂).2 eta
        rw [hUnique J hJ]
        exact hVan hmem chi hchi eta heta J₀ hJ₀
      · rintro ⟨a, ha⟩
        exact domain_memLocalSobolev_of_smooth _ contDiffOn_const ha
      · rintro ⟨a, ha⟩
        exact domain_local_generator_eq_zero hUG ha rfl
          (hDiv G hG (u - v) u hr (3 * gamma / 4) htheta₁ htheta₂)
    have hGlob : MemLocalSobolev (1 - gamma / 2) G (⇑u) ↔ u = 0 := by
      constructor
      · intro h
        rcases hG with rfl | ⟨M, rfl⟩
        · obtain ⟨a, ha⟩ := (hLocal ⊤ le_rfl (by simpa using
              (isConnected_univ : IsConnected (Set.univ : Set (Vec d))))).1.mp h
          exact domain_wholeSpace_eq_zero_of_ae_const (by omega) u ha
        · obtain ⟨a, ha⟩ := (hLocal _ le_rfl (domain_triadicCube_connected d M)).1.mp h
          have hs : (5 : ℝ) / 8 < 1 - gamma / 2 := by linarith only [hg.2]
          obtain ⟨C, _, hC⟩ := hSub M (5 / 8) hs
          exact domain_cube_eq_zero_of_ae_const (by omega) M (by norm_num) (by norm_num)
            u ha (hC u v huv)
      · rintro rfl
        exact domain_memLocalSobolev_of_smooth _ contDiffOn_const (Lp.coeFn_zero _ _ _)
    exact ⟨hLocal, hGlob, fun h => hGlob.mp (domain_memLocalSobolev_mono hCrit.le h),
      fun ⟨f, hf, he⟩ => hGlob.mp (domain_memLocalSobolev_of_smooth _ hf he)⟩

end SpontaneousStochasticity.DomainTheorem
