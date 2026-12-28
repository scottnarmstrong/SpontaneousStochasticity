module

public import SpontaneousStochasticity.Shell.Restrictions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.Actions

/-! # Averaging over the shells above a cutoff -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

/-- Keep the low shells and replace all higher shells by a second sample. -/
@[expose] def joinAt (m : ℤ) (ω η : ShellSequence d) : ShellSequence d :=
  fun i => if i ≤ m then ω i else η i

private theorem coord (I : Set ℤ) (i : I) :
    @Measurable _ _ (Shell.restrictionSigma I Set.univ) _
      (fun ω : ShellSequence d => ω i) := by
  let : MeasurableSpace (ShellSequence d) := Shell.restrictionSigma I Set.univ
  apply Shell.measurable_shellField_iff_eval.mpr
  intro x
  apply Measurable.of_comap_le
  rw [Shell.restrictionSigma_eq_iSup]
  exact le_iSup_of_le i.val (le_iSup_of_le i.property (le_iSup_of_le x
    (le_iSup_of_le (Set.mem_univ _) le_rfl)))

theorem joinAt_low (m : ℤ) :
    @Measurable _ _ ((Shell.lowerSigma m Set.univ).prod inferInstance) _
      (Function.uncurry (joinAt (d := d) m)) := by
  refine @Measurable.of_eval _ _ _ ((Shell.lowerSigma m Set.univ).prod inferInstance) _ _ fun i => ?_
  by_cases h : i ≤ m
  · simp only [Function.uncurry, joinAt, ite_eq_left h]
    exact (coord (d := d) (Set.Iic m) ⟨i, h⟩).comp measurable_fst
  · simp only [Function.uncurry, joinAt, ite_eq_right h]
    exact (ShellField.measurable_shellCoordinate i).comp measurable_snd

theorem joinAt_meas (m : ℤ) : Measurable (Function.uncurry (joinAt (d := d) m)) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ≤ m
  · simp only [Function.uncurry, joinAt, ite_eq_left h]
    exact (ShellField.measurable_shellCoordinate i).comp measurable_fst
  · simp only [Function.uncurry, joinAt, ite_eq_right h]
    exact (ShellField.measurable_shellCoordinate i).comp measurable_snd

/-- Independence makes replacement by an independent upper tail law preserving. -/
theorem joinAt_mp (law : ShellLaw d γ cstar P) (m : ℤ) :
    MeasurePreserving (Function.uncurry (joinAt m)) (P.toMeasure.prod P.toMeasure) P.toMeasure := by
  let L := fun ω : ShellSequence d => fun i : Set.Iic m => ω i
  let H := fun ω : ShellSequence d => fun i : Set.Ioi m => ω i
  let J := fun p : (Set.Iic m → ShellField d) × (Set.Ioi m → ShellField d) =>
    fun i : ℤ => if h : i ≤ m then p.1 ⟨i, h⟩ else p.2 ⟨i, lt_of_not_ge h⟩
  have hL : @Measurable _ _ (Shell.lowerSigma m Set.univ) _ L :=
    @Measurable.of_eval _ _ _ (Shell.lowerSigma m Set.univ) _ _ (coord (Set.Iic m))
  have hH : @Measurable _ _ (Shell.upperSigma m) _ H :=
    @Measurable.of_eval _ _ _ (Shell.upperSigma m) _ _ (coord (Set.Ioi m))
  have l := hL.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have u := hH.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hJ : Measurable J := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ≤ m
    · simp only [J, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [J, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  have hi : IndepFun L H P.toMeasure :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (Shell.indep_lowerSigma_upperSigma law m) hL.comap_le) hH.comap_le
  refine ⟨joinAt_meas m, ?_⟩
  have e : Function.uncurry (joinAt (d := d) m) = J ∘ Prod.map L H := by
    funext p i
    by_cases h : i ≤ m <;> simp [Function.uncurry, joinAt, J, L, H, h]
  rw [e, ← Measure.map_map hJ (l.prodMap u), ← Measure.map_prod_map _ _ l u,
    ← hi.map_prod_eq_prod_map_map l.aemeasurable u.aemeasurable,
    Measure.map_map hJ (l.prodMk u)]
  convert Measure.map_id (μ := P.toMeasure) using 2
  ext ω i
  by_cases h : i ≤ m <;> simp [J, L, H, h]

theorem join_mem {m : ℤ} {s : Set (ShellSequence d)}
    (hs : MeasurableSet[Shell.lowerSigma m Set.univ] s) (ω η : ShellSequence d) :
    joinAt m ω η ∈ s ↔ ω ∈ s := by
  obtain ⟨t, _, rfl⟩ := hs
  simp only [Set.mem_preimage]
  apply iff_of_eq
  apply congrArg (· ∈ t)
  funext p
  simp [joinAt, show p.1.val ≤ m from p.1.property]

theorem join_low_eq {m : ℤ} {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : ShellSequence d → E} (hf : Measurable[Shell.lowerSigma m Set.univ] f)
    (ω η : ShellSequence d) : f (joinAt m ω η) = f ω :=
  (join_mem (hf (measurableSet_singleton (f ω))) ω η).mpr rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[expose] noncomputable def avg (P : ProbabilityMeasure (ShellSequence d)) (m : ℤ)
    (f : ShellSequence d → E) (ω : ShellSequence d) :=
  ∫ η, f (joinAt m ω η) ∂P.toMeasure

/-- The integral over the replacement tail represents conditional expectation. -/
theorem avg_cond (law : ShellLaw d γ cstar P) (m : ℤ) {f : ShellSequence d → E}
    (hf : Integrable f P.toMeasure) (hm : StronglyMeasurable f) :
    avg P m f =ᵐ[P.toMeasure] P.toMeasure[f | Shell.lowerSigma m Set.univ] := by
  have mp := joinAt_mp law m
  have hi := (mp.integrable_comp hf.1).mpr hf
  have hl := Shell.restrictionSigma_le_ambient (d := d) (Set.Iic m) Set.univ
  have hav : StronglyMeasurable[Shell.lowerSigma m Set.univ] (avg P m f) := by
    exact @StronglyMeasurable.integral_prod_right' _ _ _ (Shell.lowerSigma m Set.univ)
      _ P.toMeasure _ _ _ _ (hm.comp_measurable (joinAt_low m))
  refine ae_eq_condExp_of_forall_setIntegral_eq hl hf
    (fun s _ _ => hi.integral_prod_left.integrableOn) ?_
    hav.aestronglyMeasurable
  intro s hs _
  have hs' := hl s hs
  have h := hf.indicator hs'
  rw [← integral_indicator hs', ← integral_indicator hs']
  conv_rhs =>
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
      (h.1.mono_measure (le_of_eq mp.map_eq)), integral_prod (fun p => s.indicator f (Function.uncurry (joinAt m) p))
        ((mp.integrable_comp h.1).mpr h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases hx : ω ∈ s
  · simp [Function.uncurry, hx, Set.indicator, join_mem hs, avg]
  · simp [Function.uncurry, hx, Set.indicator, join_mem hs]

end SpontaneousStochasticity.BlockExpansion.Conditioning
