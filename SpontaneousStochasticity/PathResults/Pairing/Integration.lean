module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Integration of the moving killed transition and of continuous pairings -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}
  {f g : Wave d}

open ProbabilityTheory

variable {F : ℝ → Wave d} {L : Vec d → PathLaw d}

/-- Absolute integrability for the product of time and cube volume. -/
abbrev joint (Q : Set (Vec d)) (h : ℝ) (F : ℝ → Wave d) :=
  Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 h)).prod (volume.restrict Q))

theorem joint_cont (hc : ContinuousOn (Function.uncurry F)
    (Icc 0 h ×ˢ closure (openCube z r))) :
    joint (openCube z r) h F ∧ ∀ s ∈ Icc 0 h, IntegrableOn (F s) (openCube z r) := by
  constructor
  · unfold joint
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod (Green.compact_cube z r))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_closure)
  intro s hs
  have hc' : ContinuousOn (F s) (closure (openCube z r)) :=
    hc.comp (f := fun x => (s,x)) (by fun_prop) fun _ hx => ⟨hs,hx⟩
  exact (hc'.integrableOn_compact (Green.compact_cube z r)).mono_set subset_closure

theorem cube_int (z : Vec d) (r : ℝ) (hc : Continuous f) : IntegrableOn f (openCube z r) :=
  (hc.continuousOn.integrableOn_compact (Green.compact_cube z r)).mono_set subset_closure

private theorem measurable_killed (ho : IsOpen Q) (hL : Measurable L)
    (hc : Continuous (Function.uncurry F)) :
    Measurable (fun p : ℝ × Vec d => killedAt Q L p.1 (F p.1) p.2) := by
  let K : Kernel (ℝ × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.2).toMeasure, measurable_subtype_coe.comp (hL.comp measurable_snd)⟩
  let : IsMarkovKernel K := by
    constructor
    intro p
    change IsProbabilityMeasure (L p.2).toMeasure
    infer_instance
  let S : Set ((ℝ × Vec d) × ContinuousPath (Vec d)) :=
    {p | ENNReal.ofReal p.1.1 < ContinuousPath.exitTime Q p.2}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_fst.comp measurable_fst).ennreal_ofReal
    ((ContinuousPath.measurable_exitTime Q ho).comp measurable_snd)
  let A (p : (ℝ × Vec d) × ContinuousPath (Vec d)) := F p.1.1 (p.2 p.1.1.toNNReal)
  have hc' : Continuous A := by
    apply hc.comp (f := fun p : (ℝ × Vec d) × ContinuousPath (Vec d) =>
      (p.1.1,p.2 p.1.1.toNNReal))
    exact (continuous_fst.comp continuous_fst).prodMk
      (ContinuousEval.continuous_eval.comp (continuous_snd.prodMk (by fun_prop)))
  have he : (fun p : ℝ × Vec d => killedAt Q L p.1 (F p.1) p.2) =
      fun p => ∫ w, S.indicator A (p, w) ∂K p := by
    funext p
    unfold killedAt
    have hs : MeasurableSet {w : ContinuousPath (Vec d) |
        ENNReal.ofReal p.1 < ContinuousPath.exitTime Q w} :=
      ContinuousPath.measurableSet_lt_exitTime Q ho p.1.toNNReal
    rw [← integral_indicator hs]
    rfl
  rw [he]
  exact ((hc'.measurable.indicator hS).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).measurable

private theorem killed_bound (L : Vec d → PathLaw d) (t : ℝ) (x : Vec d)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ y ∈ Q, ‖f y‖ ≤ B) : ‖killedAt Q L t f x‖ ≤ B := by
  let S := {w : ContinuousPath (Vec d) | ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  refine (norm_setIntegral_le_of_norm_le_const (μ := (L x).toMeasure)
    (C := B) (s := S) (f := fun w => f (w t.toNNReal)) (measure_lt_top _ _) ?_).trans ?_
  · intro w hw
    exact hf _ (ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal hw)
  · exact mul_le_of_le_one_right hb (by
      unfold Measure.real
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact prob_le_one))

/-- The transition of a continuous moving load is jointly integrable in
the time and starting point, after multiplication by a continuous test. -/
theorem joint_killed (hL : Measurable L) (hh : 0 < h) (hg : Continuous g)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 h ×ˢ univ)) :
    joint (openCube z r) h (fun s x => g x * killedAt (openCube z r) L s (F s) x) := by
  let Q := openCube z r
  let c (s : ℝ) := max 0 (min h s)
  have hclamp (s) : c s ∈ Icc 0 h := ⟨le_max_left _ _, max_le hh.le (min_le_left _ _)⟩
  have hc' : Continuous (Function.uncurry fun s => F (c s)) :=
    hc.comp_continuous (f := fun p : ℝ × Vec d => (c p.1, p.2))
      (by unfold c; fun_prop) (fun p => ⟨hclamp _, mem_univ _⟩)
  have ho : IsOpen Q := (viscousCube_domain z r).1
  let := Green.finite_cube z r
  let : IsFiniteMeasure (volume.restrict (Ioc 0 h)) := isFiniteMeasure_restrict.mpr
    measure_Ioc_lt_top.ne
  obtain ⟨A,hA⟩ := (Green.compact_cube z r).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (Green.compact_cube z r)).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  have hm := (hg.measurable.comp measurable_snd).mul (measurable_killed ho hL hc')
  apply Integrable.of_bound (C := A * max B 0)
  · apply hm.aestronglyMeasurable.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod ho.measurableSet)] with p hp
    have e : c p.1 = p.1 := by unfold c; rw [min_eq_right hp.1.2, max_eq_right hp.1.1.le]
    simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry, e, Q]
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod ho.measurableSet)] with p hp
  change ‖g p.2 * killedAt Q L p.1 (F p.1) p.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA _ (subset_closure hp.2)) (norm_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_left (killed_bound L _ _ (le_max_right _ _) fun y hy =>
      (hB (p.1,y) ⟨Ioc_subset_Icc_self hp.1,subset_closure hy⟩).trans (le_max_left _ _))
        ((norm_nonneg _).trans (hA _ (subset_closure hp.2))))

theorem joint.time (hi : joint Q h F) :
    IntegrableOn (fun s => ∫ x in Q, F s x) (Ioc 0 h) := hi.integral_prod_left

theorem joint.space (hi : joint Q h F) :
    IntegrableOn (fun x => ∫ s in Ioc 0 h, F s x) Q := hi.integral_prod_right

theorem joint.swap_integrals (hi : joint Q h F) :
    (∫ x in Q, ∫ s in Ioc 0 h, F s x) = ∫ s in Ioc 0 h, ∫ x in Q, F s x :=
  (integral_integral_swap hi).symm

end

end SpontaneousStochasticity.PathResults.Pairing
