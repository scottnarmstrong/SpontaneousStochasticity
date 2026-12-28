module

public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import MarkovProcess.Path.ExitTime
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.Prod
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.StoppedDirichlet

/-! # Splitting the zero-discount occupation at a bounded horizon -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory Set
open DivergenceFormProcess.StoppedDirichlet
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

/-- Occupation of a cube before both the first exit and the observation horizon. -/
@[expose] def cubeStoppedIntegral {d : ℕ} (Q : Set (Vec d)) (t : NNReal)
    (f : Q →ᵇ ℝ) (w : ContinuousPath (Vec d)) : ℝ :=
  ∫ s in {s : ℝ | (0 ≤ s ∧ ENNReal.ofReal s < ContinuousPath.exitTime Q w) ∧ s < (t : ℝ)},
    extendCubeDatum Q f (w (Real.toNNReal s))

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {Q : Set E} {F : E → ℝ}

private theorem occupationTimes_eq_Ico {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) :
    {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < τ} = Ico 0 τ.toReal := by
  ext s
  exact and_congr_right (fun hs => ENNReal.ofReal_lt_iff_lt_toReal hs hτ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem stoppedTimes_eq_Ico (w : ContinuousPath E) (t : NNReal) :
    {s : ℝ | (0 ≤ s ∧ ENNReal.ofReal s < ContinuousPath.exitTime Q w) ∧ s < (t : ℝ)} =
      Ico 0 (ContinuousPath.exitTimeTrunc Q t w : ℝ) := by
  ext s
  constructor
  · rintro ⟨⟨hs, hτ⟩, ht⟩
    refine ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs ENNReal.coe_ne_top).mp ?_⟩
    change ENNReal.ofReal s < ((ContinuousPath.exitTimeTrunc Q t w : NNReal) : ℝ≥0∞)
    rw [ContinuousPath.coe_exitTimeTrunc_ennreal]
    exact lt_min hτ ((ENNReal.ofReal_lt_iff_lt_toReal hs ENNReal.coe_ne_top).mpr ht)
  · rintro ⟨hs, ht⟩
    have h := (ENNReal.ofReal_lt_iff_lt_toReal hs
      (ENNReal.coe_ne_top (r := ContinuousPath.exitTimeTrunc Q t w))).mpr ht
    rw [ContinuousPath.coe_exitTimeTrunc_ennreal, lt_min_iff] at h
    exact ⟨⟨hs, h.1⟩, (ENNReal.ofReal_lt_iff_lt_toReal hs ENNReal.coe_ne_top).mp h.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem occupationIntegral_zero_eq_interval (w : ContinuousPath E)
    (hw : ContinuousPath.exitTime Q w ≠ ⊤) :
    occupationIntegral Q 0 F w =
      ∫ s in (0 : ℝ)..(ContinuousPath.exitTime Q w).toReal, F (w (Real.toNNReal s)) := by
  rw [occupationIntegral, occupationTimes_eq_Ico hw, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]

theorem cubeStoppedIntegral_eq_interval {d : ℕ} (Q : Set (Vec d)) (t : NNReal)
    (f : Q →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    cubeStoppedIntegral Q t f w =
      ∫ s in (0 : ℝ)..(ContinuousPath.exitTimeTrunc Q t w : ℝ),
        extendCubeDatum Q f (w (Real.toNNReal s)) := by
  rw [cubeStoppedIntegral, stoppedTimes_eq_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (NNReal.zero_le_coe)]

private theorem measurable_pathIntegrand (hF : Measurable F) :
    Measurable (fun p : ContinuousPath E × ℝ => F (p.1 (Real.toNNReal p.2))) :=
  hF.comp (ContinuousEval.continuous_eval.measurable.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))

private theorem measurable_occupationOn (hF : Measurable F)
    {S : Set (ContinuousPath E × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun w : ContinuousPath E =>
      ∫ s in Prod.mk w ⁻¹' S, F (w (Real.toNNReal s))) := by
  have hmeas := ((measurable_pathIntegrand hF).indicator hS).stronglyMeasurable
    |>.integral_prod_right' (ν := volume)
  convert hmeas.measurable using 1
  funext w
  rw [← integral_indicator (measurable_prodMk_left hS)]
  rfl

private theorem measurableSet_occupationTimes (hQ : IsOpen Q) :
    MeasurableSet {p : ContinuousPath E × ℝ | 0 ≤ p.2 ∧
      ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1} :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst))

theorem measurable_viscous_occupationIntegral_zero (hQ : IsOpen Q) (hF : Measurable F) :
    Measurable (occupationIntegral Q 0 F) := by
  unfold occupationIntegral
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact measurable_occupationOn hF (measurableSet_occupationTimes hQ)

theorem integrable_viscous_cubeStoppedIntegral {d : ℕ} (z : Vec d) (r : ℝ) (t : NNReal)
    (f : openCube z r →ᵇ ℝ) (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] :
    Integrable (cubeStoppedIntegral (openCube z r) t f) μ := by
  let Q := openCube z r
  have hQ : IsOpen Q := by
    rw [show Q = openCube z r from rfl, FractionalNecas.necas_cube_eq_axisCube]
    exact isOpen_axisCube _ _
  have hm : Measurable (cubeStoppedIntegral Q t f) :=
    measurable_occupationOn (measurable_extendCubeDatum z r f)
      ((measurableSet_occupationTimes hQ).inter (measurableSet_lt measurable_snd measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (‖f‖ * (t : ℝ)) (ae_of_all _ fun w => ?_)
  rw [cubeStoppedIntegral, stoppedTimes_eq_Ico]
  refine (norm_setIntegral_le_of_norm_le_const (C := ‖f‖) measure_Ico_lt_top fun s _ => ?_).trans ?_
  · exact (Real.norm_eq_abs _).trans_le (abs_extendCubeDatum_le_norm z r f _)
  · rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal NNReal.zero_le_coe]
    exact mul_le_mul_of_nonneg_left (ContinuousPath.exitTimeTrunc_le Q t w) (norm_nonneg _)

theorem cubeOccupation_zero_split {d : ℕ} (z : Vec d) (r : ℝ) (t : NNReal)
    (f : openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d))
    (hw : ContinuousPath.exitTime (openCube z r) w ≠ ⊤) :
    cubeOccupation (openCube z r) 0 f w =
      cubeStoppedIntegral (openCube z r) t f w +
        (survivalEvent (openCube z r) t).indicator
          (fun w => cubeOccupation (openCube z r) 0 f (ContinuousPath.shift t w)) w := by
  let Q := openCube z r
  let F := extendCubeDatum Q f
  let g (s : ℝ) := F (w (Real.toNNReal s))
  have hgm : Measurable g := (measurable_pathIntegrand (measurable_extendCubeDatum z r f)).comp
    (measurable_const.prodMk measurable_id)
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound (C := ‖f‖)
      measure_Ioc_lt_top hgm.aestronglyMeasurable (ae_of_all _ fun s => ?_))
    exact (Real.norm_eq_abs _).trans_le (abs_extendCubeDatum_le_norm z r f _)
  rw [cubeStoppedIntegral_eq_interval]
  change occupationIntegral Q 0 F w = _ + _
  rw [occupationIntegral_zero_eq_interval w hw]
  by_cases ht : w ∈ survivalEvent Q t
  · have hadd := ContinuousPath.exitTime_shift_add Q w t ht
    have hfin : ContinuousPath.exitTime Q (ContinuousPath.shift t w) ≠ ⊤ := by
      intro h
      rw [h, top_add] at hadd
      exact hw hadd.symm
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfin ENNReal.coe_ne_top, ENNReal.coe_toReal, add_comm] at hr
    rw [indicator_of_mem ht, exitTimeTrunc_of_mem_survivalEvent ht]
    change (∫ s in (0 : ℝ)..(ContinuousPath.exitTime Q w).toReal, g s) =
      (∫ s in (0 : ℝ)..(t : ℝ), g s) + occupationIntegral Q 0 F (ContinuousPath.shift t w)
    rw [occupationIntegral_zero_eq_interval _ hfin]
    have htrans :
        (∫ s in (0 : ℝ)..(ContinuousPath.exitTime Q (ContinuousPath.shift t w)).toReal,
          F (ContinuousPath.shift t w (Real.toNNReal s))) =
        ∫ s in (0 : ℝ)..(ContinuousPath.exitTime Q (ContinuousPath.shift t w)).toReal,
          g ((t : ℝ) + s) := by
      rw [intervalIntegral.integral_of_le ENNReal.toReal_nonneg,
        intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [ContinuousPath.shift_apply]
      change F (w (t + Real.toNNReal s)) = F (w (Real.toNNReal ((t : ℝ) + s)))
      have heq : Real.toNNReal ((t : ℝ) + s) = t + Real.toNNReal s :=
        (Real.toNNReal_add (NNReal.zero_le_coe (q := t)) hs.1.le).trans
          (congrArg (· + Real.toNNReal s) (Real.toNNReal_coe (r := t)))
      exact congrArg (fun u => F (w u)) heq.symm
    rw [htrans, intervalIntegral.integral_comp_add_left, add_zero, hr,
      intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _)]
  · rw [indicator_of_notMem ht, add_zero, exitTimeTrunc_of_notMem_survivalEvent ht,
      ENNReal.coe_toNNReal_eq_toReal]

end

end SpontaneousStochasticity.Viscous
