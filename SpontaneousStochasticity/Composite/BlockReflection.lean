module

public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Blocks.RetainedSums
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
import SpontaneousStochasticity.Shell.Actions

/-! # The retained shell σ-algebra and the lower-block sign change -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization MeasureTheory ProbabilityTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Reverse the signs on a finite set of shell indices. -/
@[expose] noncomputable def blockReflect (I : Finset ℤ) (j : ShellSequence d) : ShellSequence d :=
  fun k => if k ∈ I then ShellField.negate (j k) else j k

private theorem blockReflect_measurable (I : Finset ℤ) : Measurable (blockReflect (d := d) I) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k ∈ I
  · simp only [blockReflect, hk, ite_true]
    exact ShellField.measurable_negate.comp (ShellField.measurable_shellCoordinate (d := d) k)
  · simpa only [blockReflect, hk, ite_false] using
      ShellField.measurable_shellCoordinate (d := d) k

/-- The measure is invariant under the lower-block reflection, by the
independence and marginal sign symmetry of the shells. -/
theorem blockReflect_measurePreserving (hP : ShellLaw d gamma cstar P) (I : Finset ℤ) :
    MeasurePreserving (blockReflect I) P.toMeasure P.toMeasure := by
  have hm := blockReflect_measurable (d := d) I
  have hneg := Shell.measurePreserving_negate hP
  obtain ⟨h, _, _, _, _, _⟩ := hP
  have hind : iIndepFun (fun k (j : ShellSequence d) => blockReflect I j k) P.toMeasure := by
    let f (k : ℤ) (u : ShellField d) := if k ∈ I then ShellField.negate u else u
    have hf (k : ℤ) : Measurable (f k) := by
      by_cases hk : k ∈ I
      · simpa only [f, hk, ite_true] using ShellField.measurable_negate (d := d)
      · simp only [f, hk, ite_false]
        exact measurable_id
    exact h.independent.comp f hf
  have hcoord (k : ℤ) :
      Measure.map (fun j : ShellSequence d => blockReflect I j k) P.toMeasure =
        Measure.map (fun j : ShellSequence d => j k) P.toMeasure := by
    by_cases hk : k ∈ I
    · change Measure.map (fun j : ShellSequence d => (if k ∈ I then ShellField.negate (j k) else j k))
        P.toMeasure = _
      simp only [hk, ite_true]
      calc
        _ = Measure.map (fun j : ShellSequence d => j k)
            (Measure.map ShellField.negateSequence P.toMeasure) :=
          (Measure.map_map (ShellField.measurable_shellCoordinate k) hneg.measurable).symm
        _ = _ := by rw [hneg.map_eq]
    · simp only [blockReflect, hk, ite_false]
  refine ⟨hm, ?_⟩
  calc
    _ = Measure.infinitePi (fun k => Measure.map (fun j => blockReflect I j k) P.toMeasure) :=
      hind.map_fun_eq_infinitePi_map (fun k => (measurable_pi_apply k).comp hm)
    _ = Measure.infinitePi (fun k => Measure.map (fun j : ShellSequence d => j k) P.toMeasure) :=
      congrArg Measure.infinitePi (funext hcoord)
    _ = P.toMeasure := by
      have he := h.independent.map_fun_eq_infinitePi_map ShellField.measurable_shellCoordinate
      change Measure.map id P.toMeasure = _ at he
      rw [Measure.map_id] at he
      exact he.symm

/-- The reflection commutes with the spatial shifts. -/
theorem blockReflect_translate (I : Finset ℤ) (z : Vec d) (j : ShellSequence d) :
    blockReflect I (ShellField.translateSequence z j) =
      ShellField.translateSequence z (blockReflect I j) := by
  funext k
  apply ShellField.ext
  intro x
  by_cases hk : k ∈ I
  · simp only [blockReflect, ShellField.translateSequence_apply, hk, ite_true,
      ShellField.negate_apply, ShellField.translate_apply]
  · simp only [blockReflect, ShellField.translateSequence_apply, hk, ite_false]

/-- Retained indices are fixed by the reflection. -/
theorem blockReflect_apply_retained (I : Finset ℤ) (j : ShellSequence d)
    {k : ℤ} (hk : k ∉ I) : blockReflect I j k = j k := by
  simp only [blockReflect, hk, ite_false]

private theorem blockReflect_retainedPartial (b : ℤ) (omitted I : Finset ℤ)
    (N : ℕ) (j : ShellSequence d) :
    Blocks.retainedShellPartial b omitted ∅ N (blockReflect I j) =
      Blocks.retainedShellPartial b omitted I N j := by
  apply ContinuousMap.ext
  intro x
  rw [Blocks.retainedShellPartial_apply, Blocks.retainedShellPartial_apply]
  apply Finset.sum_congr rfl
  intro n _
  let k := b - (n : ℤ)
  change Blocks.retainedShellWeight omitted ∅ k • blockReflect I j k x =
    Blocks.retainedShellWeight omitted I k • j k x
  by_cases ho : k ∈ omitted
  · simp only [Blocks.retainedShellWeight, ho, ite_true, zero_smul]
  · by_cases hf : k ∈ I
    · simp only [Blocks.retainedShellWeight, ho, hf, Finset.notMem_empty,
        ite_false, ite_true, one_smul, neg_one_smul, blockReflect, ShellField.negate_apply]
    · simp only [Blocks.retainedShellWeight, ho, hf, Finset.notMem_empty,
        ite_false, one_smul, blockReflect]

/-- Reflection of an unflipped sum inserts exactly the prescribed signs.
This identity also holds on samples where the sum uses its zero value. -/
theorem blockReflect_retainedShellSum (b : ℤ) (omitted I : Finset ℤ)
    (j : ShellSequence d) :
    Blocks.retainedShellSum b omitted ∅ (blockReflect I j) =
      Blocks.retainedShellSum b omitted I j := by
  have he := funext (fun N => blockReflect_retainedPartial b omitted I N j)
  unfold Blocks.retainedShellSum
  rw [he]

/-- The neutral coefficient sum is fixed by the reflection of omitted shells. -/
theorem blockReflect_neutralShellSum (b : ℤ) (I : Finset ℤ) (j : ShellSequence d) :
    Blocks.retainedShellSum b I ∅ (blockReflect I j) = Blocks.retainedShellSum b I ∅ j := by
  rw [blockReflect_retainedShellSum]
  have he (N : ℕ) : Blocks.retainedShellPartial b I I N j =
      Blocks.retainedShellPartial b I ∅ N j := by
    apply ContinuousMap.ext
    intro x
    rw [Blocks.retainedShellPartial_apply, Blocks.retainedShellPartial_apply]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hk : b - (n : ℤ) ∈ I <;>
      simp only [Blocks.retainedShellWeight, hk, Finset.notMem_empty, ite_true, ite_false]
  unfold Blocks.retainedShellSum
  rw [funext he]

private theorem indexSigma_translate (I : Set ℤ) (z : Vec d) :
    @Measurable (ShellSequence d) (ShellSequence d) (Cutoff.shellIndexSigma I)
      (Cutoff.shellIndexSigma I) (ShellField.translateSequence z) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (Algsuperdiff.Probability.indexSigma id I) ≤ _
  rw [Algsuperdiff.Probability.indexSigma, MeasurableSpace.comap_iSup]
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hk => ?_
  rw [MeasurableSpace.comap_comp]
  exact ((ShellField.measurable_translate z).comp
    (Cutoff.measurable_shellCoordinate_shellIndexSigma hk)).comap_le

/-- The σ-algebra generated by the retained shells is invariant under shifts
and independent of the σ-algebra of the omitted lower block. -/
theorem retained_block_sigma (hP : ShellLaw d gamma cstar P) (m h h₀ : ℤ) :
    let I : Set ℤ := {k | k ≤ m ∨ m + h₀ < k ∧ k ≤ m + h}
    let J : Set ℤ := Set.Ioc m (m + h₀)
    (∀ z : Vec d, @Measurable (ShellSequence d) (ShellSequence d) (Cutoff.shellIndexSigma I)
      (Cutoff.shellIndexSigma I) (ShellField.translateSequence z)) ∧
    Indep (Cutoff.shellIndexSigma I) (Cutoff.shellIndexSigma J) P.toMeasure := by
  intro I J
  refine ⟨indexSigma_translate I, ?_⟩
  have hIJ : Disjoint I J := by
    rw [Set.disjoint_left]
    intro k hk hk'
    change k ≤ m ∨ m + h₀ < k ∧ k ≤ m + h at hk
    change m < k ∧ k ≤ m + h₀ at hk'
    omega
  exact Cutoff.indep_shellIndexSigma_of_disjoint
    (CoarseObservables.cutoffABKModel P hP ⟨1, zero_lt_one⟩) hIJ

end SpontaneousStochasticity.Composite
