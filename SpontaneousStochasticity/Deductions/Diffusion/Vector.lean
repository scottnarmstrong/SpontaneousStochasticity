module

public import SpontaneousStochasticity.Deductions.Diffusion.Scalar

/-! # Brownian noise in shell coordinates -/

public section

namespace SpontaneousStochasticity.Deductions.Diffusion

open ProbabilityTheory Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom Brown
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

abbrev Path (d : ℕ) := ContinuousPath (Vec d)
abbrev Drivers (d : ℕ) := Fin d → ContinuousPath ℝ

variable (ν : Ioi (0 : ℝ)) (x : Vec d)

theorem starts : ∀ᵐ w ∂(brownianPathLaw ν x).toMeasure, w 0 = x := by
  have heq := brownianPathLaw_map_eval_pi ν x 0
  simp only [mul_zero, gaussianReal_zero_var] at heq
  have hm : Measurable (fun w : Path d => w 0) := ContinuousPath.measurable_coordinateProcess 0
  exact (ae_map_iff hm.aemeasurable (measurableSet_singleton x)).mp
    (by
      rw [heq]
      have h (i : Fin d) : ∀ᵐ y ∂Measure.pi (fun i => Measure.dirac (x i)), y i = x i := by
        refine (ae_map_iff (show Measurable (Function.eval i : Vec d → ℝ) from
          measurable_pi_apply i).aemeasurable (measurableSet_singleton (x i))).mp ?_
        change ∀ᵐ y ∂(Measure.pi fun i => Measure.dirac (x i)).map (Function.eval i), y = x i
        simp [Measure.pi_map_eval]
      exact (ae_all_iff.mpr h).mono fun y hy => funext hy)

theorem meas_noise : Measurable (Function.uncurry (noise (d := d))) :=
  measurable_path fun t => measurable_fst.add
    ((ContinuousPath.measurable_coordinateProcess t).comp measurable_snd)

theorem noise_law :
    (brownianPathLaw ν 0).toMeasure.map (noise x) = (brownianPathLaw ν x).toMeasure := by
  let c (p : Drivers d) i := center (p i)
  have hc : Measurable c := measurable_pi_iff.mpr fun i => meas_center.comp (measurable_pi_apply i)
  have hn : Measurable (noise x) := meas_noise.comp (measurable_const.prodMk measurable_id)
  have hpi : (Measure.pi fun i => brownianMotion (x i)).map c =
      Measure.pi (fun _ : Fin d => brownianMotion 0) := by
    exact (Measure.pi_map_pi (μ := fun i => brownianMotion (x i)) (f := fun _ => center)
      (fun i => meas_center.aemeasurable)).trans (congrArg Measure.pi (funext fun i => centered (x i)))
  have hb := (brownianCoordinatePath_continuous (d := d) ν).measurable
  change ((Measure.pi fun _ : Fin d => brownianMotion 0).map (brownianCoordinatePath ν)).map
    (noise x) = (Measure.pi fun i => brownianMotion (x i)).map (brownianCoordinatePath ν)
  rw [← hpi, Measure.map_map hn hb, Measure.map_map (hn.comp hb) hc]
  apply Measure.map_congr
  have hx := (ae_map_iff hb.aemeasurable
    (show MeasurableSet {w : Path d | w 0 = x} from
      (ContinuousPath.measurable_coordinateProcess 0) (measurableSet_singleton x))).mp (starts ν x)
  filter_upwards [hx] with p hp
  change brownianCoordinatePath ν p 0 = x at hp
  ext t i
  have hi := congrFun hp i
  change p i (brownianVarianceRate ν * 0) = x i at hi
  rw [mul_zero] at hi
  change x i + (p i (brownianVarianceRate ν * t) - p i 0) = _
  rw [hi, add_sub_cancel]
  rfl

theorem meas_inc (t : ℝ≥0) : Measurable (inc (d := d) t) :=
  measurable_path fun s => (ContinuousPath.measurable_coordinateProcess (t+s)).sub
    (ContinuousPath.measurable_coordinateProcess t)

private theorem pairs (s : ℝ≥0) :
    (Measure.pi fun i => brownianMotion (x i)).map (fun p : Drivers d =>
      (fun i => stop s (p i), fun i => center (ContinuousPath.shift s (p i)))) =
      ((Measure.pi fun i => brownianMotion (x i)).map (fun p : Drivers d => fun i => stop s (p i))).prod
        (Measure.pi fun _ : Fin d => brownianMotion 0) := by
  let F (w : ContinuousPath ℝ) := (stop s w, center (ContinuousPath.shift s w))
  have hf : Measurable F := (stop_borel s).prodMk
    (meas_center.comp (ContinuousPath.measurable_shift_fixed s))
  have h (i : Fin d) : MeasurePreserving F (brownianMotion (x i))
      (((brownianMotion (x i)).map (stop s)).prod (brownianMotion 0)) :=
    ⟨hf, scalar_pair _ _⟩
  have hs : ∀ i : Fin d, IsProbabilityMeasure ((brownianMotion (x i)).map (stop s)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (stop_borel s).aemeasurable).mpr inferInstance
  have hp := measurePreserving_pi (fun i => brownianMotion (x i)) _ h
  have he := measurePreserving_arrowProdEquivProdArrow _ _ (Fin d)
    (fun i => (brownianMotion (x i)).map (stop s)) (fun _ => brownianMotion 0)
  rw [Measure.pi_map_pi (μ := fun i => brownianMotion (x i)) (f := fun _ => stop s)
    (fun i => (stop_borel s).aemeasurable)]
  exact (he.comp hp).map_eq

/-- The vector future, in physical time, has the original zero-start law. -/
theorem joint_noise (t : ℝ≥0) :
    (brownianPathLaw ν x).toMeasure.map (fun w => (stop t w, inc t w)) =
      ((brownianPathLaw ν x).toMeasure.map (stop t)).prod (brownianPathLaw ν 0).toMeasure := by
  let s := brownianVarianceRate ν * t
  let b := brownianCoordinatePath (d := d) ν
  have hb := (brownianCoordinatePath_continuous (d := d) ν).measurable
  have hst (p : Drivers d) : stop t (b p) = b (fun i => stop s (p i)) := by
    ext u i
    change p i (brownianVarianceRate ν * min u t) = p i (min (brownianVarianceRate ν * u) s)
    exact congrArg (p i) (Monotone.map_min (fun _ _ h => mul_le_mul_of_nonneg_left h
      (zero_le : 0 ≤ brownianVarianceRate ν)))
  have hi (p : Drivers d) : inc t (b p) = b (fun i => center (ContinuousPath.shift s (p i))) := by
    ext u i
    simp [inc, b, brownianCoordinatePath, center, s, mul_add]
  let μ := Measure.pi fun i => brownianMotion (x i)
  let g (p : Drivers d) i := stop s (p i)
  let k (p : Drivers d) i := center (ContinuousPath.shift s (p i))
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (stop_borel s).comp (measurable_pi_apply i)
  have hk : Measurable k := measurable_pi_iff.mpr fun i =>
    (meas_center.comp (ContinuousPath.measurable_shift_fixed s)).comp (measurable_pi_apply i)
  change (μ.map b).map _ = ((μ.map b).map (stop t)).prod
    ((Measure.pi fun _ : Fin d => brownianMotion 0).map b)
  rw [Measure.map_map ((stop_borel t).prodMk (meas_inc t)) hb,
    Measure.map_map (stop_borel t) hb, show stop t ∘ b = b ∘ g from funext hst,
    ← Measure.map_map hb hg, Measure.map_prod_map _ _ hb hb, ← pairs x s,
    Measure.map_map (hb.prodMap hb) (hg.prodMk hk)]
  exact congrArg (Measure.map · μ) (funext fun p => Prod.ext (hst p) (hi p))

end

end SpontaneousStochasticity.Deductions.Diffusion
