module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Markov.PathRestart
public import MarkovProcess.Restart.CountableStoppingRestartMeasure
public import MarkovProcess.Path.StoppingTimeDyadicCeiling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Restart at almost surely finite stopping times -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology

private theorem markov_integral_composition {d : ℕ} (μ : Measure (ContinuousPath (Vec d)))
    [IsFiniteMeasure μ] (q : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)))
    [IsMarkovKernel q] (F : ContinuousPath (Vec d) →ᵇ ℝ) :
    (∫ w, F w ∂(q ∘ₘ μ)) = ∫ w, (∫ u, F u ∂q w) ∂μ := by
  have hf : Integrable F (q ∘ₘ μ) := Integrable.of_bound F.continuous.aestronglyMeasurable
    ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private theorem markov_finite_restart {d : ℕ} (L : Vec d → PathLaw d) (hL : Continuous L)
    (hLm : Measurable L) (x : Vec d)
    (hR : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (Vec d))),
      MeasurableSet[ContinuousPath.canonicalFiltration t] A →
      ((L x).toMeasure.restrict A).map (ContinuousPath.shift t) =
        ((selectedPathKernel L hLm).comap (ContinuousPath.eval t)
          (ContinuousPath.continuous_eval t).measurable) ∘ₘ (L x).toMeasure.restrict A)
    (T : ContinuousPath (Vec d) → ℝ≥0)
    (hT : IsStoppingTime ContinuousPath.canonicalFiltration (fun w => (T w : WithTop ℝ≥0)))
    (A : Set (ContinuousPath (Vec d))) (hA : MeasurableSet[hT.measurableSpace] A) :
    ((L x).toMeasure.restrict A).map (fun w => ContinuousPath.shift (T w) w) =
      ((selectedPathKernel L hLm).comap (fun w : ContinuousPath (Vec d) => w (T w))
        (ContinuousPath.measurable_eval_stoppingTime_borel T hT)) ∘ₘ (L x).toMeasure.restrict A := by
  let Q := selectedPathKernel L hLm
  let μ := (L x).toMeasure.restrict A
  let Tn (n : ℕ) (w : ContinuousPath (Vec d)) := dyadicCeiling n (T w)
  have hTn (n : ℕ) : IsStoppingTime ContinuousPath.canonicalFiltration
      (fun w => (Tn n w : WithTop ℝ≥0)) := isStoppingTime_dyadicCeiling hT n
  have hAn (n : ℕ) : MeasurableSet[(hTn n).measurableSpace] A :=
    IsStoppingTime.measurableSpace_mono hT (hTn n)
      (fun w => WithTop.coe_le_coe.mpr (le_dyadicCeiling n (T w))) A hA
  let q := Q.comap (fun w : ContinuousPath (Vec d) => w (T w)) (ContinuousPath.measurable_eval_stoppingTime_borel T hT)
  have hshift := ContinuousPath.measurable_shift_stoppingTime T hT
  let left : FiniteMeasure (ContinuousPath (Vec d)) :=
    ⟨μ.map (fun w => ContinuousPath.shift (T w) w), Measure.isFiniteMeasure_map _ _⟩
  let right : FiniteMeasure (ContinuousPath (Vec d)) := ⟨q ∘ₘ μ, inferInstance⟩
  suffices h : left = right from congrArg FiniteMeasure.toMeasure h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  let E (y : Vec d) := ∫ u, F u ∂(L y).toMeasure
  have hE : Continuous E := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL
  have hEbound (y : Vec d) : ‖E y‖ ≤ ‖F‖ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := (L y).toMeasure) (ae_of_all _ F.norm_coe_le_norm)
  have hstep (n : ℕ) : (∫ w, F (ContinuousPath.shift (Tn n w) w) ∂μ) =
      ∫ w, E (w (Tn n w)) ∂μ := by
    have h := ContinuousPath.restrict_map_shift_stoppingTime_eq_pathKernel_comp_of_restart_on_range
      Q x (Tn n) (hTn n) (countable_range_dyadicCeiling_comp n T)
      (fun s _ => hR s) A (hAn n)
    exact (StoppingTime.setIntegral_integral_kernel_of_restrict_map
      (L x).toMeasure
      (Q.comap (fun w : ContinuousPath (Vec d) => w (Tn n w)) (ContinuousPath.measurable_eval_stoppingTime_borel _ (hTn n)))
      (fun w => ContinuousPath.shift (Tn n w) w)
      (ContinuousPath.measurable_shift_stoppingTime _ (hTn n)) A h
      F F.continuous.stronglyMeasurable ‖F‖ F.norm_coe_le_norm).symm
  have hhL : Tendsto (fun n => ∫ w, F (ContinuousPath.shift (Tn n w) w) ∂μ)
      atTop (𝓝 (∫ w, F (ContinuousPath.shift (T w) w) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · intro n
      exact (F.continuous.measurable.comp
        (ContinuousPath.measurable_shift_stoppingTime _ (hTn n))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun w => F.norm_coe_le_norm _
    · exact ae_of_all _ fun w => (F.continuous.tendsto _).comp
        (ContinuousPath.continuous_shift.tendsto _ |>.comp
          ((tendsto_dyadicCeiling (T w)).prodMk_nhds tendsto_const_nhds))
  have hhR : Tendsto (fun n => ∫ w, E (w (Tn n w)) ∂μ)
      atTop (𝓝 (∫ w, E (w (T w)) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · intro n
      exact (hE.measurable.comp
        (ContinuousPath.measurable_eval_stoppingTime_borel _ (hTn n))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun w => hEbound _
    · exact ae_of_all _ fun w => ((hE.comp w.continuous).tendsto _).comp
        (tendsto_dyadicCeiling (T w))
  change (∫ w, F w ∂μ.map (fun w => ContinuousPath.shift (T w) w)) =
    ∫ w, F w ∂(q ∘ₘ μ)
  rw [integral_map hshift.aemeasurable F.continuous.aestronglyMeasurable,
    markov_integral_composition μ q F]
  exact tendsto_nhds_unique hhL (hhR.congr fun n => (hstep n).symm)

/-- Dyadic ceilings give restart for these path laws at finite stopping
times. Truncation on the slices of a possibly infinite stopping time
then gives the raw-filtration restart on its finite part. -/
theorem selected_restart_lt_top {d : ℕ} (L : Vec d → PathLaw d) (hL : Continuous L)
    (hLm : Measurable L) (x : Vec d)
    (hR : ∀ (t : ℝ≥0) (A : Set (ContinuousPath (Vec d))),
      MeasurableSet[ContinuousPath.canonicalFiltration t] A →
      ((L x).toMeasure.restrict A).map (ContinuousPath.shift t) =
        ((selectedPathKernel L hLm).comap (ContinuousPath.eval t)
          (ContinuousPath.continuous_eval t).measurable) ∘ₘ (L x).toMeasure.restrict A)
    (τ : ContinuousPath (Vec d) → WithTop ℝ≥0)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (A : Set (ContinuousPath (Vec d))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    let μ := (L x).toMeasure.restrict (A ∩ {w | τ w < ⊤})
    μ.map (fun w => ContinuousPath.shift ((τ w).untopD 0) w) =
      μ.bind (fun w => (L (w ((τ w).untopD 0))).toMeasure) := by
  let q := (selectedPathKernel L hLm).comap (fun w : ContinuousPath (Vec d) => w ((τ w).untopD 0))
    (ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ)
  change (((L x).toMeasure.restrict (A ∩ {w | τ w < ⊤})).map
    (fun w => ContinuousPath.shift ((τ w).untopD 0) w)) =
      q ∘ₘ (L x).toMeasure.restrict (A ∩ {w | τ w < ⊤})
  rw [← StoppingTime.iUnion_stoppingTimeSlice (tau := τ) A]
  refine StoppingTime.map_restrict_iUnion_eq_comp_of_forall _ _ _
    (ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ) (StoppingTime.stoppingTimeSlice A τ)
    (fun n => StoppingTime.measurableSet_stoppingTimeSlice' hτ hA n)
    (StoppingTime.pairwise_disjoint_stoppingTimeSlice A) ?_
  intro n
  let D := StoppingTime.stoppingTimeSlice A τ n
  let T := StoppingTime.truncTime τ (n : ℝ≥0)
  have hT := StoppingTime.isStoppingTime_truncTime hτ (n : ℝ≥0)
  have hD : MeasurableSet D := StoppingTime.measurableSet_stoppingTimeSlice' hτ hA n
  have hDT : MeasurableSet[hT.measurableSpace] D := by
    rw [show hT.measurableSpace = (hτ.min_const (n : ℝ≥0)).measurableSpace from
      StoppingTime.measurableSpace_truncTime hτ (n : ℝ≥0)]
    exact StoppingTime.measurableSet_stoppingTimeSlice hτ hA n
  have htrim : ∀ᵐ w ∂(L x).toMeasure.restrict D, T w = (τ w).untopD 0 :=
    (ae_restrict_mem hD).mono fun _ hw => StoppingTime.truncTime_eq_untopD_of_mem_stoppingTimeSlice hw
  change ((L x).toMeasure.restrict D).map (fun w => ContinuousPath.shift ((τ w).untopD 0) w) =
    q ∘ₘ (L x).toMeasure.restrict D
  rw [← Measure.map_congr (htrim.mono fun w hw => congrArg (fun t => ContinuousPath.shift t w) hw),
    markov_finite_restart L hL hLm x hR T hT D hDT]
  exact Measure.comp_congr (htrim.mono fun w hw => by simp only [q, Kernel.comap_apply, hw])

end SpontaneousStochasticity.Markov
