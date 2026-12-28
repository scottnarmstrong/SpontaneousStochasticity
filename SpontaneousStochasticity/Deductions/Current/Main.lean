module

public import SpontaneousStochasticity.Deductions.Current.Results
public import SpontaneousStochasticity.Deductions.Current.Events
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Stopped
import SpontaneousStochasticity.Deductions.Current.Potential
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # The common signed event and the potential, current and path law -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open ProbabilityTheory TopologicalSpace Filter Interfaces.Event Interfaces.Current
open Interfaces.Killedgraph Interfaces.Stopped Interfaces.Invariance Interfaces.Oplimit
open CurrentResults Interfaces.Tight Interfaces.Closed
open scoped Distributions ENNReal NNReal Topology

/-- Theorem 1.7. Restrict the given limit family to the common event before
choosing the cube, the trial sequences or the starting point. -/
theorem potentialCurrentPathLaw
    (hr : relaxedEnergyStmt) (hp : uniformSobolevStmt)
    (hgraph : graphOnPathsStmt) (hstop : stoppedTestsStmt)
    (hsem : killedSemigroupStmt) (hcc : closedCubeEventExistsStmt)
    (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
        MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j, ∀ hj : j ∈ B,
          let k : A := ⟨j, hBA hj⟩
          let sample : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
          let IsTest := fun (M : ℕ+) (lam : ℝ) (f : 𝓓(triadicCube d M, ℝ))
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))) =>
              let fL2 := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp (⇑f)
              IsEqualityCasePotential hsmall sample u (fL2 - lam • u)
          let Represents := fun (M : ℕ+)
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d))))
            (v : C(Vec d, ℝ)) =>
              (∀ x ∉ (triadicCube d M : Set (Vec d)), v x = 0) ∧
                ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), v x = u x
          (∀ M : ℕ+,
            let Q := triadicCube d M
            ∀ (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu trial,
              IsBoundedEnergyTrialSequence hsmall sample u w nu trial →
              ∃! J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ),
                ∀ (w' : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu' trial',
                  IsBoundedEnergyTrialSequence hsmall sample u w' nu' trial' →
                  IsCurrentLimit trial' J ∧ ∀ phi : 𝓓(Q, ℝ),
                    (∑ i : Fin d, J i
                      (TestFunction.lineDerivCLM ℝ (basisVec i)
                        ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
                    ∫ x in (Q : Set (Vec d)), w' x * phi x) ∧
          (∀ (M : ℕ+) (lam : ℝ), 0 < lam → ∀ f : 𝓓(triadicCube d M, ℝ),
            (∃! u, IsTest M lam f u) ∧
              ∀ u, IsTest M lam f u → ∃ v, Represents M u v) ∧
          (∀ (M : ℕ+) (u w : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))),
            IsEqualityCasePotential hsmall sample u w ↔
              HasPathGeneratorValue (L k) (triadicCube d M) u (-w)) ∧
          ∀ x : Vec d,
            let Solves := fun law : PathLaw d =>
              law.toMeasure {p : ContinuousPath (Vec d) | p 0 = x} = 1 ∧
              ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                ∀ (lam : ℝ), 0 < lam → ∀ (f : 𝓓(triadicCube d M, ℝ)) u v,
                  IsTest M lam f u → Represents M u v →
                  Martingale (stoppedPotentialProcess (triadicCube d M)
                    lam v ⟨⇑f, f.continuous⟩) ContinuousPath.canonicalFiltration law.toMeasure
            Solves (L k x) ∧ ∀ law, Solves law → law = L k x := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, hcur⟩ := currentsI hr hp d _hd cstar _hcstar
  obtain ⟨b, hgph⟩ := hgraph d _hd cstar _hcstar
  obtain ⟨r, hres⟩ := hsem d _hd cstar _hcstar
  obtain ⟨e, he0, _, he⟩ := hcc d cstar _hd _hcstar
  refine ⟨⟨min g.1 (min b.1 (min r.1 e)),
    lt_min g.2.1 (lt_min b.2.1 (lt_min r.2.1 he0)), (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAreg L hL
  have heq : viscous = Viscous.livePathLawFor _hd hg := by
    funext j nu
    exact Viscous.isViscousPathFamily_unique _hd (hvis j nu)
      (Viscous.livePathLawFor_isViscousPathFamily _hd hg j nu)
  subst viscous
  have h₁ := hgamma.2.trans (min_le_right ..)
  have h₂ := h₁.trans (min_le_right ..)
  obtain ⟨C, hCA, hcS, hcM, hcF, hc⟩ :=
    hcur gamma ⟨hgamma.1, hgamma.2.trans (min_le_left ..)⟩ P hP A hAreg L hL
  obtain ⟨G, _, _, hgM, hgF, hG⟩ :=
    hgph gamma ⟨hgamma.1, h₁.trans (min_le_left ..)⟩ P hP A hAreg L hL
  obtain ⟨R, _, _, hrM, hrF, hR⟩ :=
    hres gamma ⟨hgamma.1, h₂.trans (min_le_left ..)⟩ P hP A hAreg L hL
  obtain ⟨Acc, hAcc⟩ := he gamma hgamma.1 (h₂.trans (min_le_right ..)) P hP
  obtain ⟨B, hB, hs, hm, hf⟩ := signed_core hP hcS hcM hcF
    (hgM.inter (hrM.inter hAcc.1))
    (full_inter hgM hgF (hrM.inter hAcc.1) (full_inter hrM hrF hAcc.1 hAcc.2.1))
  have hBA : B ⊆ A := fun _ hj => hCA (hB hj).1
  have hBcc : B ⊆ Acc := fun _ hj => (hB hj).2.2.2
  let hreg : B ⊆ OmegaReg d gamma := hBA.trans hAreg
  let laws := fun j : B => L ⟨j.1, hBA j.2⟩
  have hselected : selectedOnEvent _hd hg hreg laws := fun j =>
    LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily _hd hg hvis hL ⟨j.1, hBA j.2⟩
  have hcompact (j : B) : Interfaces.Markov.selectedCompactUniform _hd hg
      ⟨j.1, hreg j.2⟩ (laws j) := hL.2.2.2 ⟨j.1, hBA j.2⟩
  refine ⟨B, hBA, hm, hf, ?_⟩
  intro j hj k sample IsTest Represents
  have hmem := hB hj
  let js : B := ⟨j, hj⟩
  have hcommon : j ∈ omegaCur gamma (fun _ => C) Acc B Set.univ :=
    ⟨⟨⟨⟨hreg hj, Set.mem_iInter.mpr fun _ => hmem.1⟩, hmem.2.2.2⟩, hj⟩, Set.mem_univ _⟩
  have hpot (M : ℕ+) (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) :=
    potential_tests _hd hg P hAcc sample (hBcc hj) M (by
      intro a H T ht u w
      obtain ⟨U, hu, _, hU, _⟩ := (hR k hmem.2.2.1 M).2.2.1 a
      rw [Killedgraph.killedgraph_dirichlet_unique hg sample M a ht hu]
      have h := hU (a.1 • u + w) u
      rw [isKilledGraphResolvent, sub_add_cancel_left] at h
      exact (hG k hmem.2.1 M u w).trans h) lam hlam f
  refine ⟨?_, ?_, hG k hmem.2.1, ?_⟩
  · intro M Q u w nu trial ht
    apply currentsLimitDivergence hg sample _ u w nu trial ht
    intro v z nu' t ht'
    exact (hc k hmem.1 M ⟨1, one_pos⟩ v z nu' t ht'.1 (weak_trials ht')).2 ht'
  · intro M lam hlam f
    exact ⟨(hpot M lam hlam f).1, (hpot M lam hlam f).2.1⟩
  · intro x Solves
    have ht := hstop d _hd gamma hg P (fun _ => C) Acc Acc B Set.univ hreg laws hs hselected
      hcompact hAcc hBcc js hcommon false x
    have hsolve := ht.2.1
    refine ⟨⟨hsolve.1, ?_⟩, ?_⟩
    · intro M hx lam hlam f u v hf hv
      exact hsolve.2 M hx lam hlam f v (((hpot M lam hlam f).2.2 v).2 ⟨u, hf, hv⟩)
    · intro law hlaw
      apply ht.2.2 law
      refine ⟨hlaw.1, ?_⟩
      intro M hx lam hlam f v hv
      obtain ⟨u, hu, hv'⟩ := ((hpot M lam hlam f).2.2 v).1 hv
      exact hlaw.2 M hx lam hlam f u v hu hv'

end SpontaneousStochasticity.Deductions.Current
