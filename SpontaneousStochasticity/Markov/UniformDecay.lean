module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import MarkovProcess.Feller.Semigroup
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform decay of transition tests and the Feller property -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

private theorem markov_uniform_eval_integral {d : ℕ} (L : Vec d → PathLaw d) (hL : Continuous L)
    (K : Set (Vec d)) (hK : IsCompact K) (f : Vec d →ᵇ ℝ) (s : ℝ≥0)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ K,
      ‖(∫ w, f (w t) ∂(L x).toMeasure) - ∫ w, f (w s) ∂(L x).toMeasure‖ ≤ eps := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ContinuousPath (Vec d))
  let a := eps / 2
  let b := a / (2 * ‖f‖ + 1)
  have ha : 0 < a := half_pos heps
  have hb : 0 < b := by dsimp [b]; positivity
  have hT := isTightMeasureSet_of_isCompact_closure (hK.image hL).closure
  obtain ⟨C, hC, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    hT (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb)
  have hcont : Continuous (fun p : ℝ≥0 × ContinuousPath (Vec d) => f (p.2 p.1) - f (p.2 s)) :=
    (f.continuous.comp (continuous_snd.eval continuous_fst)).sub
      (f.continuous.comp ((ContinuousPath.continuous_eval s).comp continuous_snd))
  have hloc : ∀ᶠ t in 𝓝 s, ∀ w ∈ C, ‖f (w t) - f (w s)‖ < a :=
    hC.eventually_forall_of_forall_eventually fun w _ =>
      hcont.norm.tendsto (s, w) |>.eventually (by simpa only [sub_self, norm_zero] using eventually_lt_nhds ha)
  filter_upwards [hloc] with t ht
  intro x hx
  let μ := (L x).toMeasure
  let G (w : ContinuousPath (Vec d)) := f (w t) - f (w s)
  have hfi (r : ℝ≥0) : Integrable (fun w : ContinuousPath (Vec d) => f (w r)) μ :=
    Integrable.of_bound (f.continuous.comp (ContinuousPath.continuous_eval r)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun w => f.norm_coe_le_norm (w r))
  have h₁ : ‖∫ w in C, G w ∂μ‖ ≤ a := by
    have h := norm_integral_le_of_norm_le_const
      (μ := μ.restrict C) ((ae_restrict_mem hC.isClosed.measurableSet).mono fun w hw => (ht w hw).le)
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    refine h.trans ?_
    have hp : (μ C).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (prob_le_one (μ := μ))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp ha.le
  have h₂ : ‖∫ w in Cᶜ, G w ∂μ‖ ≤ a := by
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict Cᶜ) (C := 2 * ‖f‖)
      (ae_of_all _ fun w : ContinuousPath (Vec d) =>
        (norm_sub_le (f (w t)) (f (w s))).trans
          (by rw [two_mul]; exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)))
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (htail μ ⟨L x, ⟨x, hx, rfl⟩, rfl⟩)
    rw [ENNReal.toReal_ofReal hb.le] at hsmall
    refine h.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans ?_)
    calc
      2 * ‖f‖ * b ≤ (2 * ‖f‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  rw [← integral_sub (hfi t) (hfi s)]
  change ‖∫ w, G w ∂μ‖ ≤ eps
  rw [← integral_add_compl hC.isClosed.measurableSet (show Integrable G μ from (hfi t).sub (hfi s))]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (add_halves eps).le)

/-- Weak continuity of paths, the prescribed time marginals and uniformly
vanishing tails of the transition tests give the C₀ Feller property. -/
theorem selected_feller_of_uniform_decay {d : ℕ} (L : Vec d → PathLaw d) (hL : Continuous L)
    (K : SubMarkovKernelSemigroup (Vec d))
    (hMarginal : ∀ t x, (L x).toMeasure.map (ContinuousPath.eval t) = K t x)
    (hDecay : ∀ (f : C₀(Vec d, ℝ)) (T : ℝ≥0) (eps : ℝ), 0 < eps →
      ∀ᶠ x in cocompact (Vec d), ∀ t : ℝ≥0, t ≤ T → ‖∫ w, f (w t) ∂(L x).toMeasure‖ < eps) :
    K.IsFellerKernelSemigroup := by
  have heval (t : ℝ≥0) (f : C₀(Vec d, ℝ)) (x : Vec d) :
      kernelIntegral (K t) f x = ∫ w, f (w t) ∂(L x).toMeasure := by
    rw [kernelIntegral, ← hMarginal t x]
    exact integral_map (ContinuousPath.continuous_eval t).measurable.aemeasurable
      (show AEStronglyMeasurable (f : Vec d → ℝ) _ from f.continuous.aestronglyMeasurable)
  have hC0 : K.MapsC0 := by
    intro t f
    have hfun : kernelIntegral (K t) f = (fun x => ∫ w, f (w t) ∂(L x).toMeasure) :=
      funext (heval t f)
    rw [hfun]
    refine ⟨?_, ?_⟩
    · exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (f.toBCF.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩)).comp hL
    · refine Metric.tendsto_nhds.mpr fun eps heps => ?_
      simpa only [dist_zero_right] using (hDecay f t eps heps).mono (fun x hx => hx t le_rfl)
  refine ⟨hC0, fun f => continuous_iff_continuousAt.mpr fun s => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  let a := eps / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, htail⟩ := mem_cocompact.mp (hDecay f (s + 1) a ha)
  have hnear := markov_uniform_eval_integral L hL C hC f.toBCF s a ha
  have hs : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
  filter_upwards [hnear, eventually_lt_nhds hs] with t ht hts
  rw [dist_eq_norm]
  have hnorm : ‖K.c0Operator hC0 t f - K.c0Operator hC0 s f‖ ≤ a + a := by
    apply (BoundedContinuousFunction.norm_le (show 0 ≤ a + a by positivity)).mpr
    intro x
    change ‖K.c0Operator hC0 t f x - K.c0Operator hC0 s f x‖ ≤ a + a
    rw [K.c0Operator_apply, K.c0Operator_apply, heval, heval]
    by_cases hx : x ∈ C
    · exact (ht x hx).trans (le_add_of_nonneg_right ha.le)
    · exact (norm_sub_le _ _).trans (add_le_add
        (htail hx t hts.le).le (htail hx s hs.le).le)
  exact hnorm.trans_lt (by dsimp [a]; linarith)

end SpontaneousStochasticity.Markov
