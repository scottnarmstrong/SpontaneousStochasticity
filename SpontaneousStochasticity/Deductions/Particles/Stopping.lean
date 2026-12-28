module

public import MarkovProcess.Trajectory.StoppingLtTop
public import MarkovProcess.Feller.Semigroup
import SpontaneousStochasticity.Deductions.Particles.Cylinders
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import MarkovProcess.Path.MeasureIdentification
import MarkovProcess.FiniteTime.MeasureFiniteRestrictionIdentification
import MarkovProcess.Path.DenseRestrictionIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong Markov restart from the Feller property on continuous paths -/

public section

namespace SpontaneousStochasticity.Deductions.Particles

open Filter MarkovProcess MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ZeroAtInfty CompactlySupported ProbabilityTheory BoundedContinuousFunction

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace S]
  [StandardBorelSpace (ContinuousPath S)]

variable (Q : Kernel S (ContinuousPath S)) [IsMarkovKernel Q]
  (K : SubMarkovKernelSemigroup S) (hK : K.IsFellerKernelSemigroup)
  (hM : ∀ t x, (Q x).map (ContinuousPath.eval t) = K t x)
  (hR : ∀ x t (A : Set (ContinuousPath S)),
    MeasurableSet[ContinuousPath.canonicalFiltration t] A →
      ((Q x).restrict A).map (ContinuousPath.shift t) =
        Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable ∘ₘ
          (Q x).restrict A)

omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
  [StandardBorelSpace (ContinuousPath S)] in
private theorem integral_composition (μ : Measure (ContinuousPath S)) [IsFiniteMeasure μ]
    (q : Kernel (ContinuousPath S) (ContinuousPath S)) [IsMarkovKernel q]
    (F : ContinuousPath S →ᵇ ℝ) :
    (∫ w, F w ∂(q ∘ₘ μ)) = ∫ w, (∫ u, F u ∂q w) ∂μ := by
  have hf : Integrable F (q ∘ₘ μ) := Integrable.of_bound F.continuous.aestronglyMeasurable
    ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

include hK hM hR in
/-- The Feller property gives continuity of finite future cylinder expectations. Passing from
countable-range stopping times to a finite stopping time gives the full restricted restart law. -/
private theorem finite_restart (x : S) (T : ContinuousPath S → ℝ≥0)
    (hT : IsStoppingTime ContinuousPath.canonicalFiltration (fun w => (T w : WithTop ℝ≥0)))
    (A : Set (ContinuousPath S)) (hA : MeasurableSet[hT.measurableSpace] A) :
    ((Q x).restrict A).map (fun w => ContinuousPath.shift (T w) w) =
      (Q.comap (fun w : ContinuousPath S => w (T w))
        (ContinuousPath.measurable_eval_stoppingTime_borel T hT)) ∘ₘ (Q x).restrict A := by
  let μ := (Q x).restrict A
  let Tn (n : ℕ) (w : ContinuousPath S) := dyadicCeiling n (T w)
  have hTn (n : ℕ) : IsStoppingTime ContinuousPath.canonicalFiltration
      (fun w => (Tn n w : WithTop ℝ≥0)) := isStoppingTime_dyadicCeiling hT n
  have hAn (n : ℕ) : MeasurableSet[(hTn n).measurableSpace] A :=
    IsStoppingTime.measurableSpace_mono hT (hTn n)
      (fun w => WithTop.coe_le_coe.mpr (le_dyadicCeiling n (T w))) A hA
  let q := Q.comap (fun w : ContinuousPath S => w (T w))
    (ContinuousPath.measurable_eval_stoppingTime_borel T hT)
  have hshift := ContinuousPath.measurable_shift_stoppingTime T hT
  apply MarkovProcess.Measure.map_denseRestriction_injective
  apply MarkovProcess.Measure.eq_of_map_finiteRestriction_eq
  intro J
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let f0 : C₀(J → S, ℝ) := ⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩
  let F : ContinuousPath S →ᵇ ℝ := f0.toBCF.compContinuous
    ⟨fun w => J.restrict (ContinuousPath.denseRestriction w),
      continuous_pi fun j => ContinuousPath.continuous_eval (DenseTime.castOrderEmbedding j)⟩
  let E (y : S) := ∫ u, F u ∂Q y
  have hE : Continuous E := continuous_cylinder_expectation Q K hK hM hR J f0
  have hEbound (y : S) : ‖E y‖ ≤ ‖F‖ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := Q y) (ae_of_all _ F.norm_coe_le_norm)
  have hstep (n : ℕ) : (∫ w, F (ContinuousPath.shift (Tn n w) w) ∂μ) =
      ∫ w, E (w (Tn n w)) ∂μ := by
    have h := ContinuousPath.restrict_map_shift_stoppingTime_eq_pathKernel_comp_of_restart_on_range
      Q x (Tn n) (hTn n) (countable_range_dyadicCeiling_comp n T)
      (fun s _ => hR x s) A (hAn n)
    exact (StoppingTime.setIntegral_integral_kernel_of_restrict_map (Q x)
      (Q.comap (fun w : ContinuousPath S => w (Tn n w)) (ContinuousPath.measurable_eval_stoppingTime_borel _ (hTn n)))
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
  rw [ContinuousPath.integral_map_denseRestriction_map_restrict,
    ContinuousPath.integral_map_denseRestriction_map_restrict]
  change (∫ w, F w ∂μ.map (fun w => ContinuousPath.shift (T w) w)) = ∫ w, F w ∂(q ∘ₘ μ)
  rw [integral_map hshift.aemeasurable F.continuous.aestronglyMeasurable,
    integral_composition μ q F]
  exact tendsto_nhds_unique hhL (hhR.congr fun n => (hstep n).symm)

include hK hM hR in
/-- Continuous paths with a Feller semigroup and deterministic restart have the strong Markov
restart property on the finite part of an arbitrary stopping time. -/
theorem restart_lt_top (x : S) (τ : ContinuousPath S → WithTop ℝ≥0)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (A : Set (ContinuousPath S)) (hA : MeasurableSet[hτ.measurableSpace] A) :
    let μ := (Q x).restrict (A ∩ {w | τ w < ⊤})
    μ.map (fun w => ContinuousPath.shift ((τ w).untopD 0) w) =
      μ.bind (fun w => Q (w ((τ w).untopD 0))) := by
  let q := Q.comap (fun w : ContinuousPath S => w ((τ w).untopD 0))
    (ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ)
  change (((Q x).restrict (A ∩ {w | τ w < ⊤})).map
    (fun w => ContinuousPath.shift ((τ w).untopD 0) w)) =
      q ∘ₘ (Q x).restrict (A ∩ {w | τ w < ⊤})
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
  have htrim : ∀ᵐ w ∂(Q x).restrict D, T w = (τ w).untopD 0 :=
    (ae_restrict_mem hD).mono fun _ hw => StoppingTime.truncTime_eq_untopD_of_mem_stoppingTimeSlice hw
  change ((Q x).restrict D).map (fun w => ContinuousPath.shift ((τ w).untopD 0) w) =
    q ∘ₘ (Q x).restrict D
  rw [← Measure.map_congr (htrim.mono fun w hw => congrArg (fun t => ContinuousPath.shift t w) hw),
    finite_restart Q K hK hM hR x T hT D hDT]
  exact Measure.comp_congr (htrim.mono fun w hw => by simp only [q, Kernel.comap_apply, hw])

end SpontaneousStochasticity.Deductions.Particles
