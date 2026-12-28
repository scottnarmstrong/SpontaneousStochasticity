module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import MarkovProcess.Path.Stopping

/-! # Deterministic restart for bounded tests and time integration -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom ProbabilityTheory
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}
local notation "W" => ContinuousPath (Vec d)

/-- Expected evaluation of a spatial test. -/
@[expose] def expect (L : Family d) (f : Vec d → ℝ) (x : Vec d) (t : ℝ≥0) : ℝ :=
  ∫ w : W, f (w t) ∂(L x).toMeasure

theorem expect_integrable (L : Family d) {f : Vec d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) (x : Vec d) (t : ℝ≥0) :
    Integrable (fun w : W => f (w t)) (L x).toMeasure :=
  Integrable.of_bound (hf.comp (ContinuousPath.continuous_eval t).measurable).aestronglyMeasurable
    B (ae_of_all _ fun w : W => hb (w t))

theorem expect_norm (L : Family d) {f : Vec d → ℝ} (_hf : Measurable f)
    {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) (x : Vec d) (t : ℝ≥0) :
    ‖expect L f x t‖ ≤ B := by
  rw [expect]
  simpa only [integral_const, probReal_univ, one_smul] using
    (norm_integral_le_of_norm_le (integrable_const (μ := (L x).toMeasure) B)
      (ae_of_all _ fun w : W => hb (w t)))

/-- Continuity of expected evaluations in time follows from path continuity
and a uniform bound on the test. -/
theorem expect_continuous (L : Family d) {f : Vec d → ℝ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) (x : Vec d) :
    Continuous (fun t : ℝ => expect L f x t.toNNReal) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact continuousAt_of_dominated
    (Eventually.of_forall fun s => (hf.measurable.comp
      (ContinuousPath.continuous_eval s.toNNReal).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun w : W => hb (w s.toNNReal))
    (integrable_const (μ := (L x).toMeasure) B)
    (ae_of_all _ fun w : W => (hf.comp (w.continuous.comp continuous_real_toNNReal)).continuousAt)

theorem expect_zero {L : Family d} (hL : markovFamily L) (f : Vec d → ℝ) (x : Vec d) :
    expect L f x 0 = f x := by
  have he : ∀ᵐ w : W ∂(L x).toMeasure, w 0 = x :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (ContinuousPath.continuous_eval 0).measurable measurable_const)).2 (hL.2.1 x)
  rw [expect, integral_congr_ae (he.mono fun w hw => congrArg f hw),
    integral_const, probReal_univ, one_smul]

theorem expect_measurable {L : Family d} (hL : markovFamily L)
    {f : Vec d → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (fun y => expect L f y t) := by
  let Q : Kernel (Vec d) W := ⟨fun y => (L y).toMeasure, measurable_subtype_coe.comp hL.1⟩
  let : IsMarkovKernel Q := ⟨fun y => (L y).2⟩
  exact (hf.comp (ContinuousPath.continuous_eval t).measurable).stronglyMeasurable.integral_kernel (κ := Q) |>.measurable

/-- The given deterministic restart identity, integrated against a bounded
test at a later time. -/
theorem expect_restart {L : Family d} (hL : markovFamily L)
    {f : Vec d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B)
    (x : Vec d) (s t : ℝ≥0) :
    expect L f x (s + t) = ∫ w : W, expect L f (w s) t ∂(L x).toMeasure := by
  let μ := (L x).toMeasure
  let Q : Kernel W W := ⟨fun w => (L (w s)).toMeasure,
    (measurable_subtype_coe.comp hL.1).comp (ContinuousPath.continuous_eval s).measurable⟩
  let : IsMarkovKernel Q := ⟨fun w => (L (w s)).2⟩
  let F : W → ℝ := fun w => f (w t)
  have hF : Measurable F := hf.comp (ContinuousPath.continuous_eval t).measurable
  have hmap : μ.map (ContinuousPath.shift s) = Q ∘ₘ μ := by
    change μ.map (ContinuousPath.shift s) = μ.bind (fun w => (L (w s)).toMeasure)
    simpa only [Measure.restrict_univ] using hL.2.2 x s univ MeasurableSet.univ
  have hI : Integrable F (Q ∘ₘ μ) :=
    Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ fun w => hb _)
  calc
    _ = ∫ w, F w ∂(μ.map (ContinuousPath.shift s)) := by
      rw [integral_map (ContinuousPath.measurable_shift_fixed s).aemeasurable hF.aestronglyMeasurable]
      rfl
    _ = ∫ w, F w ∂(Q ∘ₘ μ) := by rw [hmap]
    _ = _ := by
      rw [Measure.comp_eq_comp_const_apply] at hI ⊢
      exact (Kernel.integral_comp hI).trans (by simp only [Kernel.const_apply]; rfl)

/-- Fubini for the discounted integral of a bounded continuous spatial test. -/
theorem expect_discount_integral (L : Family d) {f : Vec d → ℝ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) {a : ℝ} (ha : 0 ≤ a)
    (x : Vec d) (t : ℝ≥0) :
    Integrable (fun w : W => ∫ s in Ioc (0 : ℝ) t.val, Real.exp (-a * s) * f (w s.toNNReal))
      (L x).toMeasure ∧
    (∫ w : W, (∫ s in Ioc (0 : ℝ) t.val, Real.exp (-a * s) * f (w s.toNNReal))
      ∂(L x).toMeasure) =
      ∫ s in Ioc (0 : ℝ) t.val, Real.exp (-a * s) * expect L f x s.toNNReal := by
  let μ := (L x).toMeasure
  let m := volume.restrict (Ioc (0 : ℝ) t.val)
  let : IsFiniteMeasure m := ⟨by
    simp only [m, Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  let g (w : W) (s : ℝ) := Real.exp (-a * s) * f (w s.toNNReal)
  have hm : Continuous (Function.uncurry g) := by
    unfold g Function.uncurry
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hf.comp (ContinuousEval.continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hI : Integrable (Function.uncurry g) (μ.prod m) := by
    apply Integrable.of_bound hm.aestronglyMeasurable B
    rw [Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun w => ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      change ‖Real.exp (-a * s) * f (w s.toNNReal)‖ ≤ B
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ 1 * ‖f (w s.toNNReal)‖ := mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1.le))
          (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hb (w s.toNNReal)
    · exact measurableSet_le hm.norm.measurable measurable_const
  refine ⟨hI.integral_prod_left, ?_⟩
  change (∫ w, (∫ s, g w s ∂m) ∂μ) = _
  rw [integral_integral_swap hI]
  exact integral_congr_ae (ae_of_all _ fun s => integral_const_mul _ _)

end

end SpontaneousStochasticity.Deductions.Dynkin
