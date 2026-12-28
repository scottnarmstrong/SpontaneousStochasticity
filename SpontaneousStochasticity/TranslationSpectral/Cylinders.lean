module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.PiSystem

/-! # Finite shell evaluations generate complex L²

The π–λ argument extends membership of cylinder indicators in a closed subspace
to membership of all measurable indicators, then to all of L².
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

variable {d : ℕ}

/-- The joint values at a finite set of shell indices and spatial points. -/
@[expose] def shellFiniteEval (s : Finset (ℤ × Vec d)) (j : ShellSequence d) (p : s) : Mat d :=
  j p.1.1 p.1.2

theorem measurable_shellFiniteEval (s : Finset (ℤ × Vec d)) :
    Measurable (shellFiniteEval s) :=
  Measurable.of_eval fun p =>
    (ShellField.measurable_eval p.1.2).comp (ShellField.measurable_shellCoordinate p.1.1)

private def evalSigma (p : ℤ × Vec d) : MeasurableSpace (ShellSequence d) :=
  (inferInstance : MeasurableSpace (Mat d)).comap (fun j => j p.1 p.2)

private theorem generateFrom_evaluations :
    (inferInstance : MeasurableSpace (ShellSequence d)) =
      MeasurableSpace.generateFrom
        (piiUnionInter (fun p : ℤ × Vec d => {t | MeasurableSet[evalSigma p] t}) univ) := by
  rw [generateFrom_piiUnionInter_measurableSet (evalSigma (d := d)) univ,
    Shell.shellSequence_measurableSpace_eq, iSup_prod]
  simp only [mem_univ, iSup_pos, evalSigma]

private theorem isPiSystem_evaluations :
    IsPiSystem (piiUnionInter (fun p : ℤ × Vec d => {t | MeasurableSet[evalSigma p] t}) univ) :=
  isPiSystem_piiUnionInter _ (fun p => @MeasurableSpace.isPiSystem_measurableSet _ (evalSigma p)) _

private theorem exists_shellFiniteEval_preimage {t : Set (ShellSequence d)}
    (ht : t ∈ piiUnionInter (fun p : ℤ × Vec d => {t | MeasurableSet[evalSigma p] t}) univ) :
    ∃ (s : Finset (ℤ × Vec d)) (B : Set (s → Mat d)),
      MeasurableSet B ∧ t = shellFiniteEval s ⁻¹' B := by
  classical
  obtain ⟨s, _, u, hu, rfl⟩ := ht
  have he (p : s) : ∃ B : Set (Mat d), MeasurableSet B ∧
      (fun j : ShellSequence d => j p.1.1 p.1.2) ⁻¹' B = u p :=
    MeasurableSpace.measurableSet_comap.mp (hu p p.property)
  choose B hB hEq using he
  refine ⟨s, ⋂ p : s, (fun a : s → Mat d => a p) ⁻¹' B p,
    MeasurableSet.iInter (fun p => measurable_pi_apply p (hB p)), ?_⟩
  ext j
  simp only [mem_iInter, mem_preimage]
  exact ⟨fun h p => show j ∈ (fun k : ShellSequence d => k p.1.1 p.1.2) ⁻¹' B p from
      hEq p ▸ h p p.property,
    fun h p hp => hEq ⟨p, hp⟩ ▸ h ⟨p, hp⟩⟩

private theorem measurableSet_shellAccumulate {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Set Ω} (hf : ∀ n, MeasurableSet (f n)) (n : ℕ) :
    MeasurableSet (accumulate f n) :=
  MeasurableSet.biUnion (Set.to_countable _) fun i _ => hf i

private theorem indicatorConstLp_shell_congr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Set Ω} (he : a = b)
    (ha : MeasurableSet a) (hb : MeasurableSet b) (c : ℂ) :
    indicatorConstLp (μ := μ) 2 ha (measure_ne_top μ _) c =
      indicatorConstLp 2 hb (measure_ne_top μ _) c := by
  subst b
  rfl

private theorem tendsto_indicator_accumulate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω} (hf : ∀ n, MeasurableSet (f n))
    (c : ℂ) :
    Tendsto (fun n => indicatorConstLp (μ := μ) 2 (measurableSet_shellAccumulate hf n)
      (measure_ne_top μ _) c) atTop
      (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top μ _) c)) := by
  apply tendsto_indicatorConstLp_set (by norm_num)
  have he (n : ℕ) : μ (accumulate f n ∆ ⋃ j, f j) = μ (⋃ j, f j) - μ (accumulate f n) := by
    have hs : accumulate f n ⊆ ⋃ j, f j := iUnion₂_subset fun j _ => subset_iUnion f j
    rw [symmDiff_of_le (show accumulate f n ≤ ⋃ j, f j from hs),
      measure_sdiff hs (measurableSet_shellAccumulate hf n).nullMeasurableSet (measure_ne_top μ _)]
  simp_rw [he]
  simpa only [tsub_self, Function.comp_def] using
    (ENNReal.continuous_sub_left (measure_ne_top μ (⋃ j, f j))).continuousAt.tendsto.comp
      (tendsto_measure_iUnion_accumulate (μ := μ) (s := f))

/-- A closed complex subspace containing all finite evaluation cylinder indicators is all of L². -/
theorem shellL2_eq_top_of_cylinder_indicators (P : ProbabilityMeasure (ShellSequence d))
    (V : Submodule ℂ (Lp ℂ 2 P.toMeasure)) (hV : IsClosed (V : Set (Lp ℂ 2 P.toMeasure)))
    (hCylinder : ∀ (s : Finset (ℤ × Vec d)) (B : Set (s → Mat d))
      (hB : MeasurableSet B) (c : ℂ),
        indicatorConstLp 2 (measurable_shellFiniteEval s hB)
          (measure_ne_top P.toMeasure _) c ∈ V) :
    V = ⊤ := by
  have hUniv (c : ℂ) : indicatorConstLp 2 MeasurableSet.univ
      (measure_ne_top P.toMeasure Set.univ) c ∈ V := by
    have h := hCylinder ∅ Set.univ MeasurableSet.univ c
    simpa only [preimage_univ] using h
  have hInd (c : ℂ) (t : Set (ShellSequence d)) (ht : MeasurableSet t) :
      indicatorConstLp 2 ht (measure_ne_top P.toMeasure _) c ∈ V := by
    induction t, ht using MeasurableSpace.induction_on_inter
        generateFrom_evaluations isPiSystem_evaluations with
    | empty => rw [indicatorConstLp_empty]; exact V.zero_mem
    | basic t ht =>
      obtain ⟨s, B, hB, rfl⟩ := exists_shellFiniteEval_preimage ht
      exact hCylinder s B hB c
    | compl t ht ih =>
      have he := indicatorConstLp_disjoint_union (μ := P.toMeasure) (p := 2)
        ht.compl ht (measure_ne_top _ _) (measure_ne_top _ _) disjoint_compl_left c
      have he' := (indicatorConstLp_shell_congr (μ := P.toMeasure) (compl_union_self t)
        (ht.compl.union ht) MeasurableSet.univ c).symm.trans he
      rw [eq_sub_of_add_eq he'.symm]
      exact V.sub_mem (hUniv c) ih
    | iUnion f hfdisj hf ih =>
      have hacc (n : ℕ) : indicatorConstLp 2 (measurableSet_shellAccumulate hf n)
          (measure_ne_top P.toMeasure _) c ∈ V := by
        induction n with
        | zero =>
          rw [indicatorConstLp_shell_congr (accumulate_zero_nat f) _ (hf 0) c]
          exact ih 0
        | succ n ihn =>
          have he := indicatorConstLp_disjoint_union (μ := P.toMeasure) (p := 2)
            (measurableSet_shellAccumulate hf n) (hf (n + 1)) (measure_ne_top _ _)
            (measure_ne_top _ _) (disjoint_accumulate hfdisj (Nat.lt_succ_self n)) c
          rw [indicatorConstLp_shell_congr (accumulate_succ f n) _
            ((measurableSet_shellAccumulate hf n).union (hf (n + 1))) c, he]
          exact V.add_mem ihn (ih (n + 1))
      exact hV.mem_of_tendsto (tendsto_indicator_accumulate hf c) (Eventually.of_forall hacc)
  apply top_unique
  intro f _
  refine Lp.induction (by norm_num) (fun z => z ∈ V) ?_ ?_ hV f
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact hInd c s hs
  · intro f g hf hg hd ihf ihg
    exact V.add_mem ihf ihg

end SpontaneousStochasticity.TranslationSpectral
