module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Deductions.Defects.Rigidity
import SpontaneousStochasticity.CurrentResults.Defects.Dyadic
import SpontaneousStochasticity.Shell.Actions

/-! # The common graph event of Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Defects

open CurrentResults CurrentResults.Defects Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

open Algsuperdiff.Frozen.Assumptions Cellprob

private theorem signed_subset {c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) {E : Set (ShellSequence d)} (hm : MeasurableSet E)
    (hp : E ∈ ae P.toMeasure) :
    ∃ B, B ⊆ E ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  have hn := Shell.measurePreserving_negate hP
  have hB := hm.inter (hm.preimage hn.measurable)
  refine ⟨_, Set.inter_subset_left, fun j => ?_, hB,
    (mem_ae_iff_prob_eq_one hB).mp (inter_mem hp (hn.quasiMeasurePreserving.tendsto_ae hp))⟩
  change (ShellField.negateSequence j ∈ E ∧
    ShellField.negateSequence (ShellField.negateSequence j) ∈ E) ↔
      (j ∈ E ∧ ShellField.negateSequence j ∈ E)
  rw [negate_twice, and_comm]

/-- Lemma 10.9. The graph estimates, local current, viscous limits and rigidity
hold simultaneously for both signs of the stream. -/
theorem localDissipation (hp : graphPairingStmt) (hg : localGradientStmt)
    (hs : uniformSobolevStmt) (hc : cellTestsStmt) : localDissipationStmt := by
  unfold localDissipationStmt OnSignedPaths
  intro d _ hd c hc'
  obtain ⟨A, B, hA, hB, hgrad⟩ := hg d hd
  obtain ⟨g₁, h₁⟩ := hgrad c hc'
  obtain ⟨g₂, h₂⟩ := hs d hd c hc'
  obtain ⟨g₃, h₃⟩ := hp d hd c hc'
  let g := min g₁.val (min g₂.val g₃.val)
  have hpos : 0 < g := lt_min g₁.2.1 (lt_min g₂.2.1 g₃.2.1)
  have hcap : g ≤ 1 / 32 := (min_le_left _ _).trans g₁.2.2
  refine ⟨⟨g, hpos, hcap⟩, ?_⟩
  intro γ h P hP hγ S hS L hL
  obtain ⟨h₁', h23⟩ := le_min_iff.mp (show γ ≤ g from h.2)
  obtain ⟨h₂', h₃'⟩ := le_min_iff.mp h23
  obtain ⟨E₁, hm₁, hp₁, _, he₁⟩ := h₁ γ ⟨h.1, h₁'⟩ P hP
  obtain ⟨E₂, hm₂, hp₂, _, he₂⟩ := h₂ γ ⟨h.1, h₂'⟩ P hP
  obtain ⟨E₃, hsub, _, hm₃, hp₃, he₃⟩ := h₃ γ ⟨h.1, h₃'⟩ P hP S hS L hL
  obtain ⟨E, hE, hsign, hm, hprob⟩ := signed_subset hP (hm₁.inter (hm₂.inter hm₃))
    (inter_mem ((mem_ae_iff_prob_eq_one hm₁).mpr hp₁)
      (inter_mem ((mem_ae_iff_prob_eq_one hm₂).mpr hp₂) ((mem_ae_iff_prob_eq_one hm₃).mpr hp₃)))
  refine ⟨E, fun _ hj => hsub (hE hj).2.2, hsign, hm, hprob, ?_⟩
  intro j hj
  obtain ⟨hj₁, hj₂, hj₃⟩ := hE hj
  let k : OmegaReg d γ := ⟨j.1, hS j.2⟩
  obtain ⟨hcube, hcut, hpair⟩ := he₃ j hj₃
  let a := 5 * γ / 4
  have hga : γ < a := by unfold a; linarith [hγ.1]
  have ha : a ≤ 1 / 2 := by unfold a; linarith [hγ.2]
  obtain ⟨K, rfl, hK, hb⟩ := he₁ k hj₁ a 1 hga ha one_pos
  have hgrad' := fun i M => hb i (cellDyadicViscosity i) (dyadic_interval i).1
    (dyadic_interval i).2 false M
  have hl := viscous_limits hγ k (L j) hpair (A a) (B a) (hB a) hK hgrad' (by
    intro M
    obtain ⟨C, hC, htrial⟩ := he₂ k hj₂ false M (1 - 3 * γ / 4)
      (by linarith [hγ.2]) (by linarith [hγ.1])
    exact ⟨C, hC, fun ν hν t => (htrial ν hν t).2⟩)
  refine ⟨⟨?_, hcube⟩, hcut, hl⟩
  unfold GraphFacts
  intro G hG u v hu
  obtain ⟨ha', hj', hdiss⟩ := hpair G hG u v hu
  refine ⟨ha', hj', rigidity hd hc hγ k (L j) hl hK _ (hA a) _ hgrad' hG hu ha' hdiss, ?_⟩
  intro χ
  obtain ⟨D, hD, hun⟩ := hdiss χ
  refine ⟨D, hD, fun _ => hun _, ?_⟩
  intro hχ
  unfold UnitApproximation at ha'
  unfold DefectLimits at hl
  obtain ⟨w, _, hw⟩ := ha'
  obtain ⟨⟨I, hi⟩, ht⟩ := hl
  obtain ⟨_, D', hD', hn, _⟩ := (ht I hi).2 G hG u v hu w (fun r => (hw r).1) χ hχ
  exact (hun D' hD') ▸ hn

private theorem project
    {P Q : ∀ (d : ℕ) [NeZero d] (γ : ℝ), (0 < γ ∧ γ ≤ (1 : ℝ) / 32) →
      OmegaReg d γ → (Vec d → PathLaw d) → (Vec d → PathLaw d) → Prop}
    (h : OnSignedPaths P)
    (f : ∀ d [NeZero d] γ hg k L R, P d γ hg k L R → Q d γ hg k L R) :
    OnSignedPaths Q := by
  unfold OnSignedPaths
  intro d _ hd c hc
  obtain ⟨g, hg⟩ := h d hd c hc
  refine ⟨g, ?_⟩
  intro γ hγ P hP hcap A hA L hL
  obtain ⟨E, hE, hi, hm, hp, he⟩ := hg γ hγ P hP A hA L hL
  exact ⟨E, hE, hi, hm, hp, fun j hj => f _ _ _ _ _ _ (he j hj)⟩

/-- Lemma 10.9. Both signs share the graph properties and cube estimates. -/
theorem graphFacts (hp : graphPairingStmt) (hg : localGradientStmt)
    (hs : uniformSobolevStmt) (hc : cellTestsStmt) : graphFactsStmt := by
  have h := localDissipation hp hg hs hc
  unfold localDissipationStmt at h
  unfold graphFactsStmt
  exact project h fun _ _ _ _ _ _ _ z => z.1

/-- Lemma 10.9(i). The uniform cutoff estimate holds on the signed event. -/
theorem cutoffBounds (hp : graphPairingStmt) (hg : localGradientStmt)
    (hs : uniformSobolevStmt) (hc : cellTestsStmt) : cutoffBoundsStmt := by
  have h := localDissipation hp hg hs hc
  unfold localDissipationStmt at h
  unfold cutoffBoundsStmt
  exact project h fun _ _ _ _ _ _ _ z => z.2.1

end SpontaneousStochasticity.Deductions.Defects
