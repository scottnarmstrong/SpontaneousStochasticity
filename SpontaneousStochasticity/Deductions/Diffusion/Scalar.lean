module

public import SpontaneousStochasticity.Deductions.Diffusion.Restart
import MarkovProcess.Path.MeasureIdentification
import MarkovProcess.FiniteTime.MeasureFiniteRestrictionIdentification

/-! # Independence of the future Brownian noise -/

public section

namespace SpontaneousStochasticity.Deductions.Diffusion

open ProbabilityTheory Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom Brown
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private theorem inj_inc {n : ℕ} : Function.Injective (@incrementsMap n 0) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n _ =>
    intro a b hab
    have hz := congrFun hab 0
    rw [incrementsMap_zero_apply, incrementsMap_zero_apply] at hz
    ext i
    induction i using Fin.induction with
    | zero => exact by simpa using hz
    | succ i hi =>
      have he := congrFun hab i.succ
      rw [incrementsMap_succ_apply, incrementsMap_succ_apply, hi] at he
      exact sub_left_inj.mp he

@[expose] def center (w : ContinuousPath ℝ) : ContinuousPath ℝ :=
  ⟨fun s => w s - w 0, w.continuous.sub continuous_const⟩

theorem meas_center : Measurable center :=
  measurable_path fun s => (ContinuousPath.measurable_coordinateProcess s).sub
    (ContinuousPath.measurable_coordinateProcess 0)

private theorem centered_eval {n : ℕ} (T : Fin n → ℝ≥0) (ht : Monotone T) (x : ℝ) :
    ((brownianMotion x).map center).map (fun w i => w (T i)) =
      (brownianMotion 0).map (fun w i => w (T i)) := by
  have hm : Measurable (@incrementsMap n 0) :=
    measurable_incrementsMap.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (fun (w : ContinuousPath ℝ) i => w (T i)) :=
    measurable_pi_iff.mpr fun i => ContinuousPath.measurable_coordinateProcess _
  have hx : ∀ᵐ w ∂brownianMotion x, w 0 = x := by
    have heq := brownianMotion_map_eval 0 x
    rw [gaussianReal_zero_var] at heq
    exact (ae_map_iff (show Measurable (fun w : ContinuousPath ℝ => w 0) from ContinuousPath.measurable_coordinateProcess 0).aemeasurable
      (measurableSet_singleton x)).mp (by rw [heq]; exact ae_dirac_iff (measurableSet_singleton x) |>.mpr rfl)
  apply (hm.measurableEmbedding inj_inc).map_injective
  rw [Measure.map_map hm he, Measure.map_map hm he, Measure.map_map (hm.comp he) meas_center]
  refine Eq.trans (Measure.map_congr (μ := brownianMotion x)
    (g := fun w => incrementsMap x (fun i => w (T i))) ?_) ?_
  · filter_upwards [hx] with w hw
    funext i
    cases n with
    | zero => exact i.elim0
    | succ n =>
      cases i using Fin.cases with
      | zero => simp [Function.comp_def, incrementsMap_zero_apply, center, hw]
      | succ i => simp [Function.comp_def, incrementsMap_succ_apply, center]
  · exact (brownianMotion_map_incrementsMap ht x).trans
      (brownianMotion_map_incrementsMap ht 0).symm

/-- Subtracting the starting position gives the law started at zero. -/
theorem centered (x : ℝ) : (brownianMotion x).map center = brownianMotion 0 := by
  have := ContinuousPath.standardBorelSpace_borel (alpha := ℝ)
  apply MarkovProcess.Measure.map_denseRestriction_injective
  apply MarkovProcess.Measure.eq_of_map_finiteRestriction_eq
  intro I
  let e := I.orderIsoOfFin rfl
  let T : FiniteOrderedTimes I.card := e.toOrderEmbedding.trans
    ((OrderEmbedding.subtype (fun t => t ∈ I)).trans DenseTime.castOrderEmbedding)
  let reindex (w : Fin I.card → ℝ) (i : I) := w (e.symm i)
  have hRe : Measurable reindex := measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)
  have hEval : Measurable (ContinuousPath.finiteEvaluation (α := ℝ) (fun i => T i)) :=
    ContinuousPath.measurable_finiteEvaluation _
  have hComp : I.restrict ∘ ContinuousPath.denseRestriction =
      reindex ∘ ContinuousPath.finiteEvaluation (α := ℝ) (fun i => T i) := by
    funext p i
    change p (DenseTime.castOrderEmbedding i.1) = p (DenseTime.castOrderEmbedding
      ((e (e.symm i) : I) : DenseTime))
    rw [OrderIso.apply_symm_apply]
  rw [Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction,
    Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction, hComp,
    ← Measure.map_map hRe hEval, ← Measure.map_map hRe hEval]
  exact congrArg (Measure.map reindex) (centered_eval _ T.monotone x)

theorem stop_borel {E : Type} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (stop (E := E) t) :=
  (stop_measurable t).mono (ContinuousPath.canonicalFiltration.le t) le_rfl

/-- At deterministic times the centered future is independent of the stopped path. -/
theorem scalar_pair (x : ℝ) (s : ℝ≥0) :
    (brownianMotion x).map (fun w => (stop s w, center (ContinuousPath.shift s w))) =
      ((brownianMotion x).map (stop s)).prod (brownianMotion 0) := by
  have hm := ContinuousPath.measurable_shift_fixed (alpha := ℝ) s
  have hX := stop_borel (E := ℝ) s
  have hY := meas_center.comp hm
  refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨C, hC, B, hB, rfl⟩
    change MeasurableSet C at hC
    change MeasurableSet B at hB
    have hr := SubMarkovKernelSemigroup.IsFellerKernelSemigroup.continuousProcess_restrict_map_shift
      heatSemigroup isConservative_heatSemigroup isFellerKernelSemigroup_heatSemigroup
      kolmogorovRegular_heatSemigroup x s _ (stop_measurable s hC)
    change ((brownianMotion x).restrict (stop s ⁻¹' C)).map (ContinuousPath.shift s) =
      brownianMotion.comap _ _ ∘ₘ ((brownianMotion x).restrict (stop s ⁻¹' C)) at hr
    erw [Measure.map_apply (hX.prodMk hY) (hC.prod hB), Set.mk_preimage_prod,
      Set.inter_comm, ← Measure.restrict_apply (hY hB), ← Measure.map_apply hY hB,
      ← Measure.map_map meas_center hm, hr, Measure.map_apply meas_center hB, Measure.bind_apply (meas_center hB)
        (Kernel.aemeasurable _), Measure.prod_prod, Measure.map_apply hX hC]
    have hb (y : ℝ) : brownianMotion y (center ⁻¹' B) = brownianMotion 0 B := by
      rw [← Measure.map_apply meas_center hB, centered]
    simp only [Kernel.comap_apply, hb, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  · rw [measure_univ, measure_univ]

end

end SpontaneousStochasticity.Deductions.Diffusion
