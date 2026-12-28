module

public import SpontaneousStochasticity.Deductions.Diffusion.Picard

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Measurability and restart of the integral equation -/

public section

namespace SpontaneousStochasticity.Deductions.Diffusion

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom Brown
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

theorem measurable_path {S E : Type} [MeasurableSpace S] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace E] [T2Space E]
    {f : S → ContinuousPath E} (hf : ∀ t, Measurable (fun x => f x t)) : Measurable f := by
  exact ContinuousMap.measurable_iff_eval.mpr hf

variable {Ω : Type} [MeasurableSpace Ω] {h : Ω → SmoothStream d}

theorem measurable_solve (hm : Measurable (Function.uncurry (fun j => drift (h j))))
    {w : Ω → ContinuousPath (Vec d)} (hw : Measurable w) :
    Measurable (fun j => solve (h j) (w j)) := by
  have aux (n : ℕ) : Measurable (fun j => picard (h j) (w j) n) := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      apply measurable_path
      intro t
      simp only [picard, Function.iterate_succ_apply', step, ContinuousMap.coe_mk]
      refine ((ContinuousPath.measurable_coordinateProcess t).comp hw).add ?_
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t.val))
        (f := fun z : Ω × ℝ => drift (h z.1) (picard (h z.1) (w z.1) n z.2.toNNReal))
      apply Measurable.stronglyMeasurable
      refine hm.comp (f := fun z : Ω × ℝ => (z.1, picard (h z.1) (w z.1) n z.2.toNNReal)) ?_
      refine measurable_fst.prodMk ?_
      exact continuous_eval.measurable.comp ((ih.comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))
  apply measurable_path
  intro t
  exact measurable_of_tendsto_metrizable
    (fun n => (ContinuousPath.measurable_coordinateProcess t).comp (aux n))
    (tendsto_pi_nhds.mpr fun j => picard_tendsto (h j) (w j) t)

@[expose] def noise (x : Vec d) (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
  ⟨fun s => x + w s, continuous_const.add w.continuous⟩

@[expose] def inc (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
  ⟨fun s => w (t+s) - w t, (ContinuousPath.shift t w).continuous.sub continuous_const⟩

theorem restart (h : SmoothStream d) (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    ContinuousPath.shift t (solve h w) = solve h (noise (solve h w t) (inc t w)) := by
  apply fixed_unique _ (solve_fixed _ _)
  ext s : 1
  let f := fun u : ℝ => drift h (solve h w u.toNNReal)
  have hi := integrand_continuous h (solve h w)
  change solve h w t + (w (t+s) - w t) +
    (∫ u in Ioc (0 : ℝ) s.val, drift h (solve h w (t + u.toNNReal))) = solve h w (t+s)
  rw [solve_eq h w (t+s), solve_eq h w t, ← intervalIntegral.integral_of_le s.2,
    ← intervalIntegral.integral_of_le t.2, ← intervalIntegral.integral_of_le (t+s).2]
  have he : (∫ u in (0 : ℝ)..s.val, drift h (solve h w (t + u.toNNReal))) =
      ∫ u in t.val..(t+s).val, f u := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun u => f (t.val + u)) (by
      intro u hu
      simp only [uIcc_of_le s.2] at hu
      change drift h _ = drift h (solve h w ((t : ℝ) + u).toNNReal)
      rw [Real.toNNReal_add t.coe_nonneg hu.1, Real.toNNReal_coe])) ?_
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    rfl
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 t.val) (hi.intervalIntegrable t.val (t+s).val)]
  abel

@[expose] def stop {E : Type} [TopologicalSpace E] (t : ℝ≥0) (w : ContinuousPath E) : ContinuousPath E :=
  ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

theorem causal (h : SmoothStream d) (w : ContinuousPath (Vec d)) {s t : ℝ≥0} (hs : s ≤ t) :
    solve h (stop t w) s = solve h w s := by
  refine tendsto_nhds_unique (picard_tendsto h (stop t w) s) ?_
  refine (picard_tendsto h w s).congr (fun n => ?_)
  induction n generalizing s with
  | zero => exact congrArg w (min_eq_left hs).symm
  | succ n ih =>
    simp only [picard, Function.iterate_succ_apply', step, ContinuousMap.coe_mk]
    refine congrArg₂ (· + ·) (congrArg w (min_eq_left hs).symm) ?_
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact congrArg (drift h) (ih ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hs))

theorem stop_measurable {E : Type} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration t] (stop (E := E) t) := by
  refine @measurable_path _ E (ContinuousPath.canonicalFiltration t) _ _ _ _ _ (stop t) ?_
  intro s
  exact (ContinuousPath.measurable_coordinateProcess_canonicalFiltration (min s t)).mono
    (ContinuousPath.canonicalFiltration.mono (min_le_right _ _)) le_rfl

end

end SpontaneousStochasticity.Deductions.Diffusion
