module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Weak convergence from compact tightness and uniqueness of the stopped tests -/

public section

namespace SpontaneousStochasticity.PathResults.Selection

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open scoped Topology

variable {d : ℕ} {S : Set (Opens (Vec d))} {V : ℕ → Family d} {U : Potentials d}

private theorem subsequence (h : selectionData S V U) (n : ℕ → ℕ)
    {y : ℕ → Vec d} {x : Vec d} (hy : Tendsto y atTop (𝓝 x)) :
    ∃ (μ : PathLaw d) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun i => V (n (k i)) (y (k i))) atTop (𝓝 μ) := by
  let B := insert x (range y)
  let A := {μ : PathLaw d | ∃ m, ∃ z ∈ B, μ = V m z}
  have hc : IsCompact (closure A) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨C, hC, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (h.2.2.1 B hy.isCompact_insert_range) ε hε
    refine ⟨C, hC, ?_⟩
    rintro μ ⟨ρ, ⟨m, z, hz, rfl⟩, rfl⟩
    exact htail _ ⟨m, z, hz, rfl⟩
  have hm (i : ℕ) : V (n i) (y i) ∈ closure A :=
    subset_closure ⟨n i, y i, mem_insert_of_mem _ (mem_range_self i), rfl⟩
  obtain ⟨μ, _, k, hk, hlim⟩ := hc.tendsto_subseq hm
  exact ⟨μ, k, hk, hlim⟩

/-- Lemma 7.5, Step 4. Every sequence of indices tending to infinity has
the same limit at moving starts. At a fixed start this law solves the tests. -/
theorem exists_limit (hl : stoppedLimitStmt) (hu : stoppedUniquenessStmt)
    (hd : 2 ≤ d) (h : selectionData S V U) :
    ∃ L : Family d, (∀ x, solvesTests U x (L x)) ∧
      ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ (y : ℕ → Vec d) (x : Vec d),
        Tendsto y atTop (𝓝 x) → Tendsto (fun i => V (n i) (y i)) atTop (𝓝 (L x)) := by
  have hex (x : Vec d) : ∃ μ, solvesTests U x μ := by
    obtain ⟨μ, k, hk, hμ⟩ := subsequence h id (tendsto_const_nhds (x := x))
    exact ⟨μ, (hl d hd S V U h k hk (fun _ => x) x tendsto_const_nhds μ hμ).1⟩
  choose L hL using hex
  refine ⟨L, hL, ?_⟩
  intro n hn y x hy
  refine tendsto_of_subseq_tendsto fun m hm => ?_
  obtain ⟨j, hj, hnj⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hm)
  have hyj := hy.comp (hm.comp hj.tendsto_atTop)
  obtain ⟨μ, k, hk, hμ⟩ := subsequence h ((n ∘ m) ∘ j) hyj
  have hsol := (hl d hd S V U h _ (hnj.comp hk) _ x
    (hyj.comp hk.tendsto_atTop) μ hμ).1
  rw [hu d hd U x μ (L x) hsol (hL x)] at hμ
  exact ⟨j ∘ k, hμ⟩

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [PseudoMetricSpace Y]
    {W : ℕ → X → Y} {F : X → Y}

/-- Approximate each limit in a converging sequence of starts by one
sufficiently late term of the corresponding sequence of laws. -/
theorem continuous_of_moving
    (hm : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ (y : ℕ → X) (x : X),
      Tendsto y atTop (𝓝 x) → Tendsto (fun i => W (n i) (y i)) atTop (𝓝 (F x))) :
    Continuous F := by
  rw [continuous_iff_seqContinuous]
  intro y x hy
  have hex (i : ℕ) : ∃ m, i ≤ m ∧ dist (W m (y i)) (F (y i)) < 1 / ((i : ℝ) + 1) := by
    have h := hm id tendsto_id (fun _ => y i) (y i) tendsto_const_nhds
    exact ((eventually_ge_atTop i).and (Metric.tendsto_nhds.mp h _
      (by positivity : 0 < (1 : ℝ) / ((i : ℝ) + 1)))).exists
  choose n hn hdist using hex
  apply (hm n (tendsto_atTop_mono hn tendsto_id) y x hy).congr_dist
  exact tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => dist_nonneg) (fun i => (hdist i).le)

/-- On compact sets, convergence along moving starts is uniform.
This applies both to the laws and to their continuous observations. -/
theorem uniform_of_moving (hF : Continuous F)
    (hm : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ (y : ℕ → X) (x : X),
      Tendsto y atTop (𝓝 x) → Tendsto (fun i => W (n i) (y i)) atTop (𝓝 (F x)))
    (B : Set X) (hB : IsCompact B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ B, dist (W n x) (F x) < ε := by
  by_contra h
  obtain ⟨n, hn, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hbad
  choose y hy hd using hbad
  obtain ⟨x, _, k, hk, hx⟩ := hB.tendsto_subseq hy
  have hl := hm (n ∘ k) (hn.comp hk.tendsto_atTop) (y ∘ k) x hx
  have hdist := hl.dist ((hF.tendsto x).comp hx)
  rw [dist_self] at hdist
  obtain ⟨i, hi⟩ := (hdist.eventually (eventually_lt_nhds hε)).exists
  exact (hd (k i)).not_gt hi

end SpontaneousStochasticity.PathResults.Selection
