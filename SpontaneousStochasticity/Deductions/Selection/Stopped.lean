module

public import SpontaneousStochasticity.Deductions.Selection.Occupations
public import SpontaneousStochasticity.Interfaces.Stopped
import SpontaneousStochasticity.Deductions.Selection.Sample
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Characterization of the selected law by discounted stopped tests -/

public section

namespace SpontaneousStochasticity.Deductions.Selection

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace
open Interfaces.Gridselect SpontaneousStochasticity.Viscous
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open scoped Distributions NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ}

private theorem tight_of_compact_path_laws {S : Set (PathLaw d)} (hS : IsCompact S) :
    IsTightMeasureSet {μ | ∃ ρ ∈ S, μ = ρ.toMeasure} := by
  let := upgradeIsCompletelyMetrizable (ContinuousPath (Vec d))
  apply (isTightMeasureSet_of_isCompact_closure hS.closure).subset
  rintro μ ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, hρ, rfl⟩

/-- Compact-uniform convergence and continuity of the positive-viscosity
families give compact containment in the space of path laws along the sequence. -/
theorem tight_of_compactUniform (hv : viscousLawsStmt) {L : Family d}
    (hL : Interfaces.Markov.selectedCompactUniform hd hg j L)
    {σ : ℕ → Ioi (0 : ℝ)} (hσ : Tendsto σ atTop zeroViscosity)
    (B : Set (Vec d)) (hB : IsCompact B) :
    IsTightMeasureSet {μ | ∃ n, ∃ x ∈ B, μ = (livePathLawFor hd hg j (σ n) x).toMeasure} := by
  let V := livePathLawFor hd hg j
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let W (n : ℕ) (x : B) := e (V (σ n) x)
  let F (x : B) := e (L x)
  have hc (n : ℕ) : Continuous (W n) :=
    e.continuous.comp (((hv.1 d hd γ hg j).1.comp (continuous_const.prodMk
      (continuous_subtype_val : Continuous ((↑) : B → Vec d)))))
  have hU : TendstoUniformly W F atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδB⟩ := hL B hB ε hε
    have hσ₀ : Tendsto (fun n => (σ n).val) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_comap_iff.mp hσ).mono_right nhdsWithin_le_nhds
    filter_upwards [hσ₀.eventually_lt_const hδ] with n hn x
    rw [dist_comm]
    exact hδB (σ n) hn x x.property
  let W' (n : ℕ) : C(B, _) := ⟨W n, hc n⟩
  let F' : C(B, _) := ⟨F, hU.continuous (Frequently.of_forall hc)⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have ht : Tendsto W' atTop (𝓝 F') := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hU
  have hcomp : IsCompact
      ((fun p : C(B, _) × B => e.symm (p.1 p.2)) '' (insert F' (range W') ×ˢ univ)) :=
    (ht.isCompact_insert_range.prod isCompact_univ).image
      (e.symm.continuous.comp (continuous_fst.eval continuous_snd))
  apply (tight_of_compact_path_laws hcomp).subset
  rintro μ ⟨n, x, hx, rfl⟩
  refine ⟨V (σ n) x, ?_, rfl⟩
  exact ⟨(W' n, ⟨x, hx⟩), ⟨mem_insert_of_mem _ (mem_range_self n), mem_univ _⟩, e.symm_apply_apply _⟩

private theorem represents_exists [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} (hA : Interfaces.Closed.isClosedCubeEvent hd hg P A)
    (hj : j.1 ∈ A) (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : 𝓓(triadicCube d M, ℝ)) :
    ∃! v, isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam (smoothDatum M f) v := by
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ ((M.val : ℤ) - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  have h := SelectionGrid.zeroKilledResolventExistsUnique hd hg P A hA j hj
    (M.val : ℤ) 0 hz lam
  exact h ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

/-- A law solves the tests of Lemma 7.5 exactly when it solves the centered
tests written with the zero-viscosity Dirichlet representatives. -/
theorem solves_representatives_iff (hv : viscousLawsStmt) {U : Potentials d}
    (hU : ∀ Q ∈ range (triadicCube d), ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      ∃ v, IsOccupationLimit (livePathLawFor hd hg j) Q a f v ∧
        (⇑v : Vec d → ℝ) = U Q a f)
    (hr : ∀ (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : 𝓓(triadicCube d M, ℝ)),
      ∃ v, isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam (smoothDatum M f) v)
    (x : Vec d) (μ : PathLaw d) :
    solvesTests U x μ ↔
      μ.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 ∧
      ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) → ∀ (a : ℝ) (ha : 0 < a)
        (f : 𝓓(triadicCube d M, ℝ)) (v : C(Vec d, ℝ)),
        isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) ⟨a, ha⟩ (smoothDatum M f) v →
        Martingale
          (stoppedPotentialProcess (triadicCube d M) a v ⟨⇑f, f.continuous⟩)
          ContinuousPath.canonicalFiltration μ.toMeasure := by
  have hmatch (M : ℕ+) (a : ℝ) (ha : 0 < a) (f : 𝓓(triadicCube d M, ℝ))
      (v : C(Vec d, ℝ))
      (hvrep : isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val)
        ⟨a, ha⟩ (smoothDatum M f) v) : (⇑v : Vec d → ℝ) = U (triadicCube d M) a f := by
    obtain ⟨w, hw, he⟩ := hU _ (mem_range_self M) a ha f
    rw [occupation_limit_unique (occupation_limit hv M ⟨a, ha⟩ f v hvrep) hw, he]
  constructor
  · rintro ⟨hx, htests⟩
    refine ⟨hx, fun M hxQ a ha f v hvrep => ?_⟩
    obtain ⟨w, hw, hwzero, hmart⟩ := htests M hxQ a ha f
    have he : w = v := by
      ext y
      by_cases hy : y ∈ (triadicCube d M : Set (Vec d))
      · exact (hw (subset_closure hy)).trans (congrFun (hmatch M a ha f v hvrep).symm y)
      · exact (hwzero y hy).trans (hvrep.1 y hy).symm
    rwa [he] at hmart
  · rintro ⟨hx, htests⟩
    refine ⟨hx, fun M hxQ a ha f => ?_⟩
    obtain ⟨v, hvrep⟩ := hr M ⟨a, ha⟩ f
    exact ⟨v, fun y _ => congrFun (hmatch M a ha f v hvrep) y, hvrep.1, htests M hxQ a ha f v hvrep⟩

/-- Proposition 2.8. For either sign, the selected law is the unique law at
the prescribed start that satisfies the discounted stopped martingale tests. -/
theorem stoppedTests (hv : viscousLawsStmt) (hs : PathResults.selectionStmt)
    (_hm : occupationMartingaleStmt) (hu : stoppedUniquenessStmt) :
    Interfaces.Stopped.stoppedTestsStmt := by
  intro d _ hd γ hg P cells Acc Aop Astar Adiss hA L hsign hselected hcompact hclosed hsub
    j _ reverse x
  dsimp only
  let signed : Astar :=
    if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
  let sample : OmegaReg d γ := ⟨signed.1, hA signed.2⟩
  have hr (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : 𝓓(triadicCube d M, ℝ)) :
      ∃! v, isZeroKilledResolvent hd hg sample 0 (pow_pos zero_lt_three M.val) lam (smoothDatum M f) v :=
    represents_exists hclosed (hsub signed.2) M lam f
  refine ⟨fun M _ a ha f => hr M ⟨a, ha⟩ f, ?_⟩
  have hre (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : 𝓓(triadicCube d M, ℝ)) :
      ∃ v, isZeroKilledResolvent hd hg sample 0 (pow_pos zero_lt_three M.val) lam (smoothDatum M f) v :=
    (hr M lam f).exists
  obtain ⟨U, hU⟩ := exists_potentials (livePathLawFor hd hg sample) (fun M a ha f => by
    obtain ⟨v, hvrep⟩ := hre M ⟨a, ha⟩ f
    exact ⟨v, occupation_limit hv M ⟨a, ha⟩ f v hvrep⟩)
  have hdata := selection_data hv dyadicViscosity_tendsto U hU
    (tight_of_compactUniform hv (hcompact signed) dyadicViscosity_tendsto)
  obtain ⟨L', _, _, hm, _, _, htests, _⟩ := hs d hd _ _ U hdata
  have hEq : L' x = L signed x := tendsto_nhds_unique
    (hm (fun _ => x) x tendsto_const_nhds) ((hselected signed x).comp dyadicViscosity_tendsto)
  have hL : solvesTests U x (L signed x) := hEq ▸ (htests x).1
  refine ⟨(solves_representatives_iff hv hU hre x _).mp hL, fun μ hμ => ?_⟩
  exact hu d hd U x μ (L signed x) ((solves_representatives_iff hv hU hre x μ).mpr hμ) hL

end

end SpontaneousStochasticity.Deductions.Selection
