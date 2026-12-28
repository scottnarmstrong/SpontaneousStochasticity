module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.PathResults.Selection.Convergence
import SpontaneousStochasticity.Markov.TestError
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Viscous.Assembly.ProbabilityBorel

/-! # Deterministic restart in the weak limit of Markov families -/

public section

namespace SpontaneousStochasticity.PathResults.Selection

open Filter Homogenization Markov MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

variable {d : ℕ} {S : Set (Opens (Vec d))} {V : ℕ → Family d} {U : Potentials d}
    {L : Family d}

private theorem compact_marginal (h : selectionData S V U) (x : Vec d) (t : ℝ≥0)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : Set (Vec d), IsCompact B ∧ ∀ n : ℕ,
      ((V n x).toMeasure {w | w t ∉ B}).toReal ≤ η := by
  obtain ⟨C, hC, hbound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (h.2.2.1 {x} isCompact_singleton) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨ContinuousPath.eval t '' C, hC.image (ContinuousPath.continuous_eval t), ?_⟩
  intro n
  let μ := (V n x).toMeasure
  have hs : {w | w t ∉ ContinuousPath.eval t '' C} ⊆ Cᶜ := fun w hw hmem =>
    hw ⟨w, hmem, rfl⟩
  have hb := (measure_mono (μ := μ) hs).trans (hbound μ ⟨n, x, rfl, rfl⟩)
  simpa only [ENNReal.toReal_ofReal hη.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

private theorem restart_difference {W : Family d} (hW : markovFamily W) (hL : Continuous L)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(W x).toMeasure) -
      (∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(W x).toMeasure) =
    ∫ w, Xi w * ((∫ u, F u ∂(W (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(W x).toMeasure := by
  let Q := selectedPathKernel W hW.1
  have hr := integral_mul_of_deterministic_restart Q x t (hW.2.2 x t)
    Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range
  have hint (M : Family d) (hm : Measurable M) :
      Integrable (fun w : ContinuousPath (Vec d) => Xi w *
        (∫ u, F u ∂(M (w t)).toMeasure)) (W x).toMeasure := by
    have hm' := (F.continuous.stronglyMeasurable.integral_kernel
      (κ := selectedPathKernel M hm)).measurable.comp (ContinuousPath.continuous_eval t).measurable
    refine Integrable.of_bound (Xi.continuous.measurable.mul hm').aestronglyMeasurable
      (‖Xi‖ * ‖F‖) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (Xi.norm_coe_le_norm _) (norm_pathLaw_integral_le _ _)
      (norm_nonneg _) (norm_nonneg _)
  simp only [Q, selectedPathKernel_apply] at hr
  rw [hr, ← integral_sub (hint W hW.1) (hint L (measurable_selected_of_continuous hL))]
  exact integral_congr_ae (ae_of_all _ fun w => (mul_sub (Xi w) _ _).symm)

variable (h : selectionData S V U) (hL : Continuous L)
    (hm : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ (y : ℕ → Vec d) (x : Vec d),
      Tendsto y atTop (𝓝 x) → Tendsto (fun i => V (n i) (y i)) atTop (𝓝 (L x)))

include h hL hm

private theorem transition_error (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure) atTop (𝓝 0) := by
  let E (μ : PathLaw d) := ∫ w, F w ∂μ.toMeasure
  have hE : Continuous E := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε / (2 * (‖Xi‖ + 1))
  let b := a / (2 * ‖F‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨B, hB, htail⟩ := compact_marginal h x t b hb
  have hlocal := uniform_of_moving (W := fun n x => E (V n x)) (hE.comp hL)
    (fun n hn y z hy => (hE.tendsto _).comp (hm n hn y z hy)) B hB a ha
  filter_upwards [hlocal] with n hn
  rw [dist_zero_right]
  refine (limitMarkov_compactError_bound (V n) L
    (Viscous.measurable_probabilityMeasure_weakBorel (h.2.1 n).1) hL x t Xi F B hB a ha.le
    (fun y hy => by rw [← dist_eq_norm]; exact (hn y hy).le)).trans_lt ?_
  have htail' : 2 * ‖F‖ * ((V n x).toMeasure {w | w t ∉ B}).toReal ≤ a := by
    calc
      _ ≤ 2 * ‖F‖ * b := mul_le_mul_of_nonneg_left (htail n) (by positivity)
      _ ≤ (2 * ‖F‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  calc
    _ ≤ ‖Xi‖ * (a + a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htail' a) (norm_nonneg _)
    _ < (‖Xi‖ + 1) * (a + a) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by dsimp [a]; field_simp; ring

private theorem limit_restart_test (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let X := Xi * F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ u, F u ∂(L y).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL)
    ‖F‖ (fun y => norm_pathLaw_integral_le (L y) F)
  let Y := Xi * G.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hm id tendsto_id (fun _ => x) x tendsto_const_nhds)
  have hdiff := (hweak X).sub (hweak Y)
  have hz := (transition_error h hL hm x t Xi F).congr
    (fun n => (restart_difference (h.2.1 n) hL x t Xi F hXi).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hz)

/-- Lemma 7.5, Step 5. The limiting laws restart at each deterministic
time, including when tested on any measurable event in the past. -/
theorem markov_limit (hstart : ∀ x, (L x).toMeasure {w | w 0 = x} = 1) :
    markovFamily L := by
  have hLm := measurable_selected_of_continuous hL
  refine ⟨hLm, hstart, ?_⟩
  intro x t A hA
  apply restart_of_stoppedPath_tests (selectedPathKernel L hLm) x t _ A hA
  intro Xi F
  have hS : Measurable[ContinuousPath.canonicalFiltration t]
      (ContinuousPath.stoppedPath (alpha := Vec d) t) :=
    Measurable.of_comap_le (markov_stoppedPath_comap t).le
  exact limit_restart_test h hL hm x t
    (Xi.compContinuous ⟨ContinuousPath.stoppedPath t, ContinuousPath.continuous_stoppedPath_operator t⟩)
    F (Xi.continuous.measurable.comp hS)

end SpontaneousStochasticity.PathResults.Selection
