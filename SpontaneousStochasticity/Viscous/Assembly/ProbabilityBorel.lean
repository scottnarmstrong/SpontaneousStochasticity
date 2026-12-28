module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Evaluation measurability implies weak Borel measurability

A countable family of rational lower bounds on the masses of finite unions
of basis opens suffices for the Portmanteau convergence criterion.
-/

public section

namespace SpontaneousStochasticity.Viscous

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

private theorem probabilityMassTopology_le_weakTopology {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (B : ℕ → Set X) (hB : IsTopologicalBasis (range B)) :
    generateFrom (range fun p : Finset ℕ × ℚ =>
      {μ : ProbabilityMeasure X | (p.2 : ℝ) < (μ (⋃ n ∈ p.1, B n) : ℝ)}) ≤
      (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := by
  let sets := range fun p : Finset ℕ × ℚ =>
    {μ : ProbabilityMeasure X | (p.2 : ℝ) < (μ (⋃ n ∈ p.1, B n) : ℝ)}
  let weak : TopologicalSpace (ProbabilityMeasure X) := inferInstance
  let mass : TopologicalSpace (ProbabilityMeasure X) := generateFrom sets
  have : @SecondCountableTopology (ProbabilityMeasure X) mass :=
    SecondCountableTopology.mk' (countable_range _)
  refine (@continuous_id_iff_le _ mass weak).mp ?_
  apply (@continuous_iff_continuousAt _ _ mass weak id).mpr
  intro μ
  let l := @nhds _ mass μ
  have : l.IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable _ mass inferInstance μ
  have : l.NeBot := @nhds_neBot _ mass μ
  change Tendsto id l (@nhds _ weak μ)
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).2 fun r hr => ?_
  have hlocal (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) :
      ∃ V ∈ range B, V ∈ 𝓝 x ∧ V ⊆ U := by
    obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    exact ⟨V, hV, (hB.isOpen hV).mem_nhds hxV, hVU⟩
  obtain ⟨T, hT, hrT, hTG⟩ := μ.exists_lt_measure_biUnion_of_isOpen hlocal hG hr
  classical
  have hidx : ∀ V : T, ∃ n, B n = V.1 := fun V => hT V.1 V.2
  choose i hi using hidx
  let J := T.attach.image i
  have hJ : (⋃ n ∈ J, B n) = ⋃ V ∈ T, V := by
    ext x
    simp only [mem_iUnion, J, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨V, rfl⟩, hx⟩
      exact ⟨V, V.2, hi V ▸ hx⟩
    · rintro ⟨V, hV, hx⟩
      exact ⟨i ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, (hi ⟨V, hV⟩).symm ▸ hx⟩
  rw [← hJ] at hrT hTG
  obtain ⟨q, hqr, hqμ⟩ := exists_rat_btwn (show (r : ℝ) < (μ (⋃ n ∈ J, B n) : ℝ) from hrT)
  have hopen : mass.IsOpen {ν : ProbabilityMeasure X |
      (q : ℝ) < (ν (⋃ n ∈ J, B n) : ℝ)} :=
    isOpen_generateFrom_of_mem (mem_range_self (J, q))
  have hl : ∀ᶠ ν in l, (q : ℝ) < (ν (⋃ n ∈ J, B n) : ℝ) :=
    @IsOpen.mem_nhds _ mass μ _ hopen hqμ
  filter_upwards [hl] with ν hν
  exact (show r < ν (⋃ n ∈ J, B n) from hqr.trans hν).trans_le
    (ProbabilityMeasure.apply_mono _ hTG)

/-- A family measurable for evaluation on Borel sets is measurable for
the Borel sigma algebra of the weak topology. -/
theorem measurable_probabilityMeasure_weakBorel {S X : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : S → ProbabilityMeasure X} (hP : Measurable P) :
    @Measurable _ _ inferInstance (borel (ProbabilityMeasure X)) P := by
  obtain ⟨B, hB⟩ := exists_seq_basis X
  let sets := range fun p : Finset ℕ × ℚ =>
    {μ : ProbabilityMeasure X | (p.2 : ℝ) < (μ (⋃ n ∈ p.1, B n) : ℝ)}
  let mass : TopologicalSpace (ProbabilityMeasure X) := generateFrom sets
  have : @SecondCountableTopology (ProbabilityMeasure X) mass :=
    SecondCountableTopology.mk' (countable_range _)
  have hm : @borel (ProbabilityMeasure X) mass ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure X)) := by
    rw [@borel_eq_generateFrom_of_subbasis _ sets mass ‹_› rfl]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨J, q⟩, rfl⟩
    have hU : MeasurableSet (⋃ n ∈ J, B n) :=
      (isOpen_biUnion fun n _ => hB.isOpen (mem_range_self n)).measurableSet
    have hmass : Measurable fun μ : ProbabilityMeasure X =>
        (μ.toMeasure (⋃ n ∈ J, B n)).toReal :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe hU).comp measurable_subtype_coe)
    exact measurableSet_lt measurable_const hmass
  exact hP.mono le_rfl ((borel_anti (probabilityMassTopology_le_weakTopology B hB)).trans hm)

end SpontaneousStochasticity.Viscous
