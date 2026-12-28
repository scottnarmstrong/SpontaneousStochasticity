module

public import SpontaneousStochasticity.Deductions.Current.Distribution
import SpontaneousStochasticity.Current.Divergence

/-! # Relaxation, uniqueness and divergence for Proposition 2.15 -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open SpontaneousStochasticity.CurrentResults Yaglom Algsuperdiff.Frozen.Assumptions Filter Homogenization Interfaces Interfaces.Current
open TopologicalSpace Interfaces.Oplimit MeasureTheory Resolvent Set
open scoped Topology ENNReal Distributions

/-- Proposition 2.15(i). Intersect the event of the lower bound with the
one on which Lemma 10.7 gives weak convergence of the gradient pairings. -/
theorem currentsI (hr : relaxedEnergyStmt) (hp : uniformSobolevStmt) : currentsOnPathsStmt := by
  intro d _ hd c hc
  obtain ⟨g, hg⟩ := hr d hd c hc
  obtain ⟨b, hb⟩ := convergence hp d hd c hc
  refine ⟨⟨min g.1 b.1, lt_min g.2.1 b.2.1, (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ h P hP hγ A hA L hL
  obtain ⟨B, hBA, hs, hm, hf, hlim⟩ :=
    hg γ ⟨h.1, h.2.trans (min_le_left _ _)⟩ P hP A hA L hL
  obtain ⟨E, _, he, hem, hep, hcur⟩ :=
    hb γ ⟨h.1, h.2.trans (min_le_right _ _)⟩ P hP A hA L hL
  refine ⟨B ∩ E, fun _ hj => hBA hj.1, fun x => and_congr (hs x) (he x), hm.inter hem,
    (mem_ae_iff_prob_eq_one (hm.inter hem)).mp
      (inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hf) ((mem_ae_iff_prob_eq_one hem).mpr hep)), ?_⟩
  intro j hj M lam Q u w nu trial hnu hw
  exact ⟨(((hlim j hj.1 M u w).2 lam).2 nu hnu).1 trial hw, hcur j hj.2 M u w nu trial⟩

/-- Uniqueness follows by testing both intrinsic currents with the same bumps. -/
theorem limitCurrentExistsUnique {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (u : ScalarL2 (Q : Set (Vec d))) {J K : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)}
    (hJ : isLimitCurrent hg j u J) (hK : isLimitCurrent hg j u K) : J = K := by
  let bump (eps : ℝ) : ContDiffBump (0 : Vec d) :=
    if h : 0 < eps then ⟨eps / 2, eps, half_pos h, half_lt_self h⟩
    else ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb (eps : ℝ) (heps : 0 < eps) : (bump eps).rOut = eps := by
    simp only [bump, dite_eq_left heps]
  funext i
  ext psi
  exact tendsto_nhds_unique (hJ i psi bump hb) (hK i psi bump hb)

/-- Theorem 1.7(i). Test the source equation and use the intrinsic pairing
to compare sequences with different sources and the same weak potential. -/
theorem currentsLimitDivergence {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hcur : ∀ (u w : ScalarL2 (Q : Set (Vec d))) nu trial,
      IsBoundedEnergyTrialSequence hg j u w nu trial →
        ∃ J, isLimitCurrent hg j u J ∧ IsCurrentLimit trial J)
    (u w : ScalarL2 (Q : Set (Vec d))) nu trial
    (htrial : IsBoundedEnergyTrialSequence hg j u w nu trial) :
    ∃! J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ),
      ∀ (w' : ScalarL2 (Q : Set (Vec d))) nu' trial',
        IsBoundedEnergyTrialSequence hg j u w' nu' trial' →
        IsCurrentLimit trial' J ∧ ∀ phi : 𝓓(Q, ℝ),
          (∑ i : Fin d, J i (TestFunction.lineDerivCLM ℝ (basisVec i)
            ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
            ∫ x in (Q : Set (Vec d)), w' x * phi x := by
  obtain ⟨J, hJ, hJlim⟩ := hcur u w nu trial htrial
  refine ⟨J, ?_, ?_⟩
  · intro w' nu' trial' ht
    obtain ⟨K, hK, hKlim⟩ := hcur u w' nu' trial' ht
    rw [limitCurrentExistsUnique hg j u hK hJ] at hKlim
    exact ⟨hKlim, SpontaneousStochasticity.Current.current_limit_negativeDivergence
      hKlim (fun f => (ht.2.2 f).2)⟩
  · intro K hK
    have hKlim := (hK w nu trial htrial).1
    funext i
    ext psi
    exact tendsto_nhds_unique (hKlim i psi) (hJlim i psi)

end SpontaneousStochasticity.Deductions.Current
