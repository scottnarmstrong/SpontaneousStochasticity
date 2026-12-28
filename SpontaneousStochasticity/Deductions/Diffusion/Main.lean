module

public import SpontaneousStochasticity.Deductions.Diffusion.Vector
import SpontaneousStochasticity.Viscous.Assembly.ProbabilityBorel

/-! # Smooth diffusion laws in Proposition 7.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Diffusion

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom Brown
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

theorem solve_borel (b : SmoothStream d) : Measurable (solve b) :=
  measurable_solve (h := fun _ => b) ((drift_continuous b).measurable.comp measurable_snd)
    measurable_id

theorem solve_past (b : SmoothStream d) (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration t, ContinuousPath.canonicalFiltration t]
      (solve b) := by
  apply Measurable.of_comap_le
  rw [ContinuousPath.canonicalFiltration, MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  have h := ((ContinuousPath.measurable_coordinateProcess s.val).comp (solve_borel b)).comp
    (stop_measurable (E := Vec d) t)
  rw [show ContinuousPath.coordinateProcess s.val ∘ solve b =
    (ContinuousPath.coordinateProcess s.val ∘ solve b) ∘ stop t from
    funext fun w => (causal b w s.property).symm]
  exact h

variable (ν : Ioi (0 : ℝ))

@[expose] def law (b : SmoothStream d) (x : Vec d) : PathLaw d :=
  (brownianPathLaw ν x).map (solve b)

theorem law_eq (b : SmoothStream d) (x : Vec d) :
    (law ν b x).toMeasure = (brownianPathLaw ν 0).toMeasure.map
      (fun z => solve b (noise x z)) := by
  have hn : Measurable (noise x) := meas_noise.comp (measurable_const.prodMk measurable_id)
  rw [law, ProbabilityMeasure.toMeasure_map, ← noise_law ν x, Measure.map_map (solve_borel b) hn]
  rfl

theorem law_meas {Ω : Type} [MeasurableSpace Ω] {h : Ω → SmoothStream d}
    (hm : Measurable (Function.uncurry (fun j => drift (h j)))) :
    Measurable (Function.uncurry fun j => law ν (h j)) := by
  let f (z : (Ω × Vec d) × Path d) := solve (h z.1.1) (noise z.1.2 z.2)
  have hf : Measurable f := measurable_solve (h := fun z : (Ω × Vec d) × Path d => h z.1.1)
    (hm.comp (measurable_fst.fst.fst.prodMk measurable_snd))
    (meas_noise.comp (measurable_fst.snd.prodMk measurable_snd))
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B hB
  change Measurable fun z : Ω × Vec d => (law ν (h z.1) z.2).toMeasure B
  simp_rw [law_eq]
  have he (z : Ω × Vec d) : (brownianPathLaw ν 0).toMeasure.map (fun p => f (z,p)) B =
      (brownianPathLaw ν 0).toMeasure (Prod.mk z ⁻¹' (f ⁻¹' B)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hB
  exact (show (fun z => (brownianPathLaw ν 0).toMeasure.map (fun p => f (z,p)) B) =
    _ from funext he).symm ▸ measurable_measure_prodMk_left (ν := (brownianPathLaw ν 0).toMeasure)
      (hf hB)

theorem law_fixed (b : SmoothStream d) : Measurable (law ν b) :=
  (law_meas ν (h := fun _ : Unit => b) ((drift_continuous b).measurable.comp
    measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)

/-- Restricting the past and then sampling independent noise gives the restart kernel. -/
private theorem restrict_pair (μ ρ : Measure (Path d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (t : ℝ≥0)
    (hj : μ.map (fun w => (stop t w, inc t w)) = (μ.map (stop t)).prod ρ)
    (A : Set (Path d)) (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
    (μ.restrict A).map (fun w => (stop t w, inc t w)) =
      ((μ.restrict A).map (stop t)).prod ρ := by
  have he : stop t ⁻¹' A = A := by
    have hu : ContinuousPath.canonicalFiltration (alpha := Vec d) t ≤
        MeasurableSpace.comap (stop t) inferInstance := by
      refine iSup_le fun s => ?_
      have he : ContinuousPath.coordinateProcess (alpha := Vec d) s.val =
          ContinuousPath.coordinateProcess s.val ∘ stop t := by
        funext w
        exact congrArg w (min_eq_left (show s.val ≤ t from s.property)).symm
      rw [he, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (ContinuousPath.measurable_coordinateProcess s.val).comap_le
    obtain ⟨B, _, rfl⟩ := hu A hA
    rw [Set.preimage_preimage, show (fun w : Path d => stop t (stop t w)) = stop t by
      ext w s : 2
      simp [stop]]
  have ha := ContinuousPath.canonicalFiltration.le t A hA
  have hp := (stop_borel (E := Vec d) t).prodMk (meas_inc t)
  have hh := congrArg (fun m : Measure (Path d × Path d) => m.restrict (A ×ˢ univ)) hj
  rw [Measure.restrict_map hp (ha.prod MeasurableSet.univ), ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_map (stop_borel t) ha, he] at hh
  simpa only [Set.mk_preimage_prod, preimage_univ, inter_univ, he] using hh

private theorem restart_law (b : SmoothStream d) (x : Vec d) (t : ℝ≥0)
    (A : Set (Path d)) (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
    ((law ν b x).toMeasure.restrict A).map (ContinuousPath.shift t) =
      ((law ν b x).toMeasure.restrict A).bind (fun w => (law ν b (w t)).toMeasure) := by
  let μ := (brownianPathLaw ν x).toMeasure
  let ρ := (brownianPathLaw ν (0 : Vec d)).toMeasure
  let m := μ.restrict (solve b ⁻¹' A)
  let y (p : Path d) := solve b p t
  let F (z : Path d × Path d) := solve b (noise (y z.1) z.2)
  have hy : Measurable y := (ContinuousPath.measurable_coordinateProcess t).comp (solve_borel b)
  have hf : Measurable F := (solve_borel b).comp
    (meas_noise.comp ((hy.comp measurable_fst).prodMk measurable_snd))
  have hj := restrict_pair μ ρ t (joint_noise ν x t) _ (solve_past b t hA)
  have hp := (stop_borel (E := Vec d) t).prodMk (meas_inc t)
  have hr : F ∘ (fun w => (stop t w, inc t w)) = ContinuousPath.shift t ∘ solve b := by
    funext w
    change solve b (noise (solve b (stop t w) t) (inc t w)) = _
    rw [causal b w le_rfl]
    exact (restart b w t).symm
  have hm : (law ν b x).toMeasure.restrict A = m.map (solve b) :=
    Measure.restrict_map (solve_borel b) (ContinuousPath.canonicalFiltration.le t _ hA)
  have hk : Measurable (fun w : Path d => (law ν b (w t)).toMeasure) :=
    measurable_subtype_coe.comp ((law_fixed ν b).comp
      (ContinuousPath.measurable_coordinateProcess t))
  ext B hB
  have hg := measurable_measure_prodMk_left (ν := ρ) (hf hB)
  rw [hm, Measure.map_map (ContinuousPath.measurable_shift_fixed t) (solve_borel b),
    ← hr, ← Measure.map_map hf hp, hj, Measure.map_apply hf hB, Measure.prod_apply (hf hB),
    lintegral_map hg (stop_borel t), Measure.bind_apply hB hk.aemeasurable,
    lintegral_map (show Measurable (fun w : Path d => (law ν b (w t)).toMeasure B) from
      (Measure.measurable_coe hB).comp hk) (solve_borel b)]
  apply lintegral_congr
  intro w
  change ρ {z | solve b (noise (solve b (stop t w) t) z) ∈ B} =
    (law ν b (solve b w t)).toMeasure B
  rw [causal b w le_rfl, law_eq, Measure.map_apply (show Measurable (fun z => solve b (noise (solve b w t) z)) from
    hf.comp (measurable_prodMk_left (x := w))) hB]
  rfl

/-- Proposition 7.8. Smooth column drifts yield jointly measurable diffusion laws
with the deterministic Markov property. -/
theorem smoothDiffusions : smoothDiffusionsStmt := by
  intro d _ Ω _ h hm ν
  refine ⟨fun j => law ν (h j), Viscous.measurable_probabilityMeasure_weakBorel
    (law_meas ν hm), fun j => ⟨⟨law_fixed ν (h j), ?_, restart_law ν (h j)⟩,
      solve (h j), solve_borel _, solve_eq _, fun _ => rfl⟩⟩
  intro x
  have ha := starts ν x
  have hs : MeasurableSet {w : Path d | w 0 = x} :=
    (ContinuousPath.measurable_coordinateProcess 0) (measurableSet_singleton x)
  change ((brownianPathLaw ν x).toMeasure.map (solve (h j))) {w | w 0 = x} = 1
  rw [Measure.map_apply (solve_borel _) hs]
  rw [← prob_compl_eq_zero_iff ((solve_borel _) hs), ← mem_ae_iff]
  filter_upwards [ha] with w hw
  change solve (h j) w 0 = x
  rw [solve_eq, hw]
  simp

end

end SpontaneousStochasticity.Deductions.Diffusion
