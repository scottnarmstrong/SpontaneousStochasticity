module

public import SpontaneousStochasticity.Shell.Restrictions
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-! # The everywhere-defined cutoff on a compact closure

Use the cofinal truncations over `(m - N, m]`. Uniform convergence is tested
in the compact-domain continuous-map space. On the complement of the
convergence event the cutoff is zero, as prescribed by the paper.
-/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Algsuperdiff.Frozen.Assumptions Homogenization Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ}

/-- The restriction to the closure of a finite lower shell sum. -/
@[expose] noncomputable def localCutoffPartial (U : Set (Vec d)) (m : ℤ)
    (N : ℕ) (j : ShellSequence d) : C(closure U, Mat d) :=
  ∑ n ∈ Finset.Ioc (m - (N : ℤ)) m, (j n).1.1.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem localCutoffPartial_apply (U : Set (Vec d)) (m : ℤ)
    (N : ℕ) (j : ShellSequence d) (x : closure U) :
    localCutoffPartial U m N j x = ∑ n ∈ Finset.Ioc (m - (N : ℤ)) m, j n x.1 := by
  simp only [localCutoffPartial, ContinuousMap.sum_apply, ContinuousMap.comp_apply]
  rfl

/-- The locally observable cutoff, including its value when the sum fails to converge. -/
@[expose] noncomputable def localCutoff (U : Set (Vec d)) [CompactSpace (closure U)]
    (m : ℤ) (j : ShellSequence d) : C(closure U, Mat d) := by
  classical
  exact if CauchySeq (fun N => localCutoffPartial U m N j) then
    limUnder atTop (fun N => localCutoffPartial U m N j) else 0

theorem localCutoff_eq_of_tendsto {U : Set (Vec d)} [hU : CompactSpace (closure U)]
    {m : ℤ} {j : ShellSequence d} {f : C(closure U, Mat d)}
    (h : Tendsto (fun N => localCutoffPartial U m N j) atTop (𝓝 f)) :
    localCutoff U m j = f := by
  rw [localCutoff, ite_eq_left (Tendsto.cauchySeq h)]
  exact h.limUnder_eq

theorem localCutoff_eq_zero_of_not_cauchy {U : Set (Vec d)} [hU : CompactSpace (closure U)]
    {m : ℤ} {j : ShellSequence d}
    (h : ¬ CauchySeq (fun N => localCutoffPartial U m N j)) :
    localCutoff U m j = 0 := by
  rw [localCutoff, ite_eq_right h]

private theorem measurable_dense_eval {X Y S : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace S]
    {δ : ℕ → X} (hδ : DenseRange δ) {F : S → C(X, Y)}
    (hF : ∀ i, Measurable fun s => F s (δ i)) : Measurable F := by
  refine (ContinuousMap.measurable_iff_eval (g := F)).2 fun x => ?_
  have hx : x ∈ closure (Set.range δ) := hδ x
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.1 hx
  choose i hi using hv
  exact measurable_of_tendsto_metrizable' atTop
    (fun n => by
      change Measurable (fun s => F s (v n))
      rw [← hi n]
      exact hF (i n))
    (tendsto_pi_nhds.2 fun s => ((F s).continuous.tendsto x).comp ht)

private theorem measurable_localCutoffPartial (U : Set (Vec d)) [hU : CompactSpace (closure U)]
    {δ : ℕ → U} (hδ : DenseRange (Set.inclusion (subset_closure : U ⊆ closure U) ∘ δ))
    (m : ℤ) (N : ℕ) :
    @Measurable (ShellSequence d) C(closure U, Mat d) (Shell.lowerSigma m U) _
      (localCutoffPartial U m N) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m U
  have hb : BorelSpace (Mat d) := by
    change BorelSpace (Fin d → Fin d → ℝ)
    infer_instance
  have hsc : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  refine @measurable_dense_eval (closure U) (Mat d) (ShellSequence d) _ _ _ _ hsc _
    hb (Shell.lowerSigma m U) _ hδ (localCutoffPartial U m N) ?_
  intro i
  change Measurable (fun j => localCutoffPartial U m N j
    ⟨(δ i).1, subset_closure (δ i).2⟩)
  simp only [localCutoffPartial_apply]
  apply Finset.measurable_sum
  intro n hn
  have hn' : n ≤ m := (Finset.mem_Ioc.1 hn).2
  rw [measurable_iff_comap_le]
  change _ ≤ Shell.lowerSigma m U
  rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup]
  exact le_iSup_of_le n (le_iSup_of_le hn'
    (le_iSup_of_le (δ i).1 (le_iSup_of_le (δ i).2 le_rfl)))

private theorem measurableSet_cauchySeq_of_measurable {S E : Type*}
    [MeasurableSpace S] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {F : ℕ → S → E}
    (hF : ∀ n, Measurable (F n)) : MeasurableSet {s | CauchySeq (fun n => F n s)} := by
  rw [show {s | CauchySeq (fun n => F n s)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ i), ⋂ (_ : N ≤ j),
        {s | dist (F i s) (F j s) < (1 : ℝ) / (k + 1)} by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun i j hi hj => hN i hi j hj⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun i hi j hj => (hN i j hi hj).trans hk⟩]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((hF i).dist (hF j)) measurable_const

/-- A countable dense sequence of evaluations in the open window suffices to
measure the full cutoff on its closure, including the zero fallback. -/
theorem measurable_localCutoff_of_dense {U : Set (Vec d)} [hU : CompactSpace (closure U)]
    {δ : ℕ → U} (hδ : DenseRange (Set.inclusion (subset_closure : U ⊆ closure U) ∘ δ))
    (m : ℤ) :
    @Measurable (ShellSequence d) C(closure U, Mat d) (Shell.lowerSigma m U) _
      (localCutoff U m) := by
  classical
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m U
  let metric : PseudoMetricSpace C(closure U, Mat d) :=
    @ContinuousMap.instPseudoMetricSpace (closure U) (Mat d) _ hU (by infer_instance)
  have hsc : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  have hscMap : SecondCountableTopology C(closure U, Mat d) :=
    @ContinuousMap.instSecondCountableTopology (closure U) (Mat d) _ _ _ _ hsc
  let G := {j : ShellSequence d | CauchySeq (fun N => localCutoffPartial U m N j)}
  have hN := measurable_localCutoffPartial U hδ m
  have hG : MeasurableSet G := @measurableSet_cauchySeq_of_measurable _ _ (Shell.lowerSigma m U) metric hscMap _ ⟨rfl⟩ _ hN
  let F : ℕ → ShellSequence d → C(closure U, Mat d) :=
    fun N => G.piecewise (localCutoffPartial U m N) (fun _ => 0)
  refine measurable_of_tendsto_metrizable' (f := F) atTop
    (fun N => (hN N).piecewise hG measurable_const) (tendsto_pi_nhds.2 fun j => ?_)
  change Tendsto (fun N => F N j) atTop (𝓝 (localCutoff U m j))
  by_cases hj : j ∈ G
  · have hc : CauchySeq (fun N => localCutoffPartial U m N j) := hj
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
    simpa only [F, Set.piecewise_eq_of_mem G _ _ hj, localCutoff_eq_of_tendsto hf] using hf
  · rw [localCutoff_eq_zero_of_not_cauchy hj]
    simpa only [F, Set.piecewise_eq_of_notMem G _ _ hj] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : C(closure U, Mat d))) atTop (𝓝 0))

/-- The local cutoff is measurable from the evaluations in the open window. -/
theorem measurable_localCutoff {U : Set (Vec d)} [CompactSpace (closure U)]
    (hne : U.Nonempty) (m : ℤ) :
    @Measurable (ShellSequence d) C(closure U, Mat d) (Shell.lowerSigma m U) _
      (localCutoff U m) := by
  let : Nonempty U := hne.to_subtype
  obtain ⟨δ, hδ⟩ := TopologicalSpace.exists_dense_seq U
  have hinc := (denseRange_inclusion_iff (subset_closure : U ⊆ closure U)).2 Set.Subset.rfl
  exact measurable_localCutoff_of_dense (hinc.comp hδ (continuous_inclusion subset_closure)) m

/-- Addition by `v` as a homeomorphism of the two compact closures. -/
@[expose] noncomputable def localCutoffTranslateClosure (U : Set (Vec d)) (v : Vec d) :
    (closure U : Set (Vec d)) ≃ₜ (closure ((fun x => x + v) '' U) : Set (Vec d)) :=
  let e := Homeomorph.addRight v
  (e.isEmbedding.homeomorphImage (closure U)).trans (Homeomorph.setCongr (e.image_closure U))

theorem localCutoffTranslateClosure_apply (U : Set (Vec d)) (v : Vec d)
    (x : closure U) :
    (localCutoffTranslateClosure U v x).1 = x.1 + v :=
  rfl

/-- Translation commutes with the cutoff on every sample, including when
the shell sums fail to converge. -/
theorem localCutoff_translate (U : Set (Vec d)) (v : Vec d) (m : ℤ)
    (j : ShellSequence d) [CompactSpace (closure U)]
    [CompactSpace (closure ((fun x => x + v) '' U))] (x : closure U) :
    localCutoff ((fun x => x + v) '' U) m j (localCutoffTranslateClosure U v x) =
      localCutoff U m (ShellField.translateSequence v j) x := by
  let V := (fun x => x + v) '' U
  let e := localCutoffTranslateClosure U v
  let eMap : C(closure U, closure V) := ⟨e, e.continuous⟩
  let eInv : C(closure V, closure U) := ⟨e.symm, e.symm.continuous⟩
  let F := fun N => localCutoffPartial V m N j
  let G := fun N => localCutoffPartial U m N (ShellField.translateSequence v j)
  have he (N : ℕ) : (F N).comp eMap = G N := by
    ext y
    simp only [F, G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, eMap, e, localCutoffTranslateClosure_apply, localCutoffPartial_apply,
      ShellField.translateSequence_apply, ShellField.translate_apply]
  have he' (N : ℕ) : (G N).comp eInv = F N := by
    rw [← he]
    ext y
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, eMap, eInv, e.apply_symm_apply]
  by_cases hF : CauchySeq F
  · obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hF
    have hg : Tendsto G atTop (𝓝 (f.comp eMap)) := by
      simpa only [Function.comp_def, he] using
        ((ContinuousMap.continuous_precomp eMap).tendsto f).comp hf
    rw [localCutoff_eq_of_tendsto hf, localCutoff_eq_of_tendsto hg]
    rfl
  · have hG : ¬ CauchySeq G := by
      intro h
      obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h
      have hf : Tendsto F atTop (𝓝 (g.comp eInv)) := by
        simpa only [Function.comp_def, he'] using
          ((ContinuousMap.continuous_precomp eInv).tendsto g).comp hg
      exact hF hf.cauchySeq
    rw [localCutoff_eq_zero_of_not_cauchy hF, localCutoff_eq_zero_of_not_cauchy hG]
    rfl

theorem localCutoff_translate_openCube (z v : Vec d) (r : ℝ) :
    (fun x => x + v) '' openCube z r = openCube (z + v) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro i hi
    have h := hy i hi
    change z i - r / 2 < y i ∧ y i < z i + r / 2 at h
    change z i + v i - r / 2 < y i + v i ∧ y i + v i < z i + v i + r / 2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro hx
    refine ⟨x - v, ?_, sub_add_cancel x v⟩
    intro i hi
    have h := hx i hi
    change z i + v i - r / 2 < x i ∧ x i < z i + v i + r / 2 at h
    change z i - r / 2 < x i - v i ∧ x i - v i < z i + r / 2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end SpontaneousStochasticity.CoarseObservables
