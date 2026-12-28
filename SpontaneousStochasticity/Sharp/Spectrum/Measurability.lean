module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Shell.SampleSpace
import MarkovProcess.Examples.HeatSemigroup

/-! # Measurability of the shell observation

The variable-time Gaussian integration is represented using a fixed standard
Gaussian on tuples, including at zero time.
-/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Algsuperdiff.Frozen.Assumptions
open scoped NNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The drift component at a fixed point is a measurable observation. -/
theorem measurable_drift_fixed (x : Vec d) (i : Fin d) :
    Measurable (fun j : ShellSequence d => drift j x i) := by
  unfold drift
  apply Finset.measurable_sum
  intro k _
  have h : Continuous (fun j : ShellField d => j.deriv x (basisVec k) k i) :=
    (continuous_apply i).comp ((continuous_apply k).comp
      ((ShellField.continuous_eval_deriv x).clm_apply continuous_const))
  exact h.measurable.comp (measurable_pi_apply 0)

/-- Translating the shell translates its drift by the same vector. -/
theorem drift_translate (j : ShellSequence d) (x z : Vec d) :
    drift (ShellField.translateSequence z j) x = drift j (x + z) := by
  funext i
  simp only [drift, ShellField.translateSequence_apply, ShellField.translate_deriv]

/-- Joint measurability in the sample and the spatial evaluation point. -/
theorem measurable_drift_joint (i : Fin d) :
    Measurable (fun p : ShellSequence d × Vec d => drift p.1 p.2 i) := by
  have h := (measurable_drift_fixed (0 : Vec d) i).comp Shell.measurable_translate_joint
  simpa only [Function.comp_def, drift_translate, zero_add] using h

/-- A tuple of independent centered Gaussians of common variance is the
image of the standard Gaussian under multiplication by the standard deviation. -/
theorem gaussian_pi_eq_map (v : ℝ≥0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 v) =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (fun w : Vec d => Real.sqrt v • w) := by
  symm
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (fun w i => Real.sqrt v * w i) = _
  have h : Measurable (fun w : ℝ => Real.sqrt v * w) := by fun_prop
  have (i : Fin d) : IsProbabilityMeasure ((gaussianReal 0 1).map
      (fun w : ℝ => Real.sqrt v * w)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun _ => h.aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_eq_map_add_sqrt_mul 0 v]
  simp only [zero_add]

@[expose] noncomputable def scaledIncrement (s : ℝ) (w : Vec d) : Vec d :=
  Real.sqrt (2 * s.toNNReal : ℝ≥0) • w

theorem measurable_scaledIncrement :
    Measurable (fun p : ℝ × Vec d => scaledIncrement p.1 p.2) := by
  unfold scaledIncrement
  fun_prop

@[expose] noncomputable def signalWeight (i : Fin d) (k s : ℝ) (y : Vec d) : ℝ :=
  Real.exp (4 * s * k ^ 2) * Real.cos (2 * k * y i) -
    Real.exp (s * k ^ 2) * Real.cos (k * y i)

theorem measurable_signalWeight (i : Fin d) (k : ℝ) :
    Measurable (fun p : ℝ × Vec d => signalWeight i k p.1 p.2) := by
  unfold signalWeight
  fun_prop

private noncomputable def signalIntegrand (i : Fin d) (k : ℝ)
    (p : ((ShellSequence d × ℝ) × Vec d) × Vec d) : ℝ :=
  drift p.1.1.1 (p.1.2 + scaledIncrement p.1.1.2 p.2) i *
    signalWeight i k p.1.1.2 (scaledIncrement p.1.1.2 p.2)

private theorem measurable_signalIntegrand (i : Fin d) (k : ℝ) :
    Measurable (signalIntegrand i k) := by
  have hs : Measurable (fun p : ((ShellSequence d × ℝ) × Vec d) × Vec d =>
      scaledIncrement p.1.1.2 p.2) :=
    measurable_scaledIncrement.comp ((measurable_snd.comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hx : Measurable (fun p : ((ShellSequence d × ℝ) × Vec d) × Vec d => p.1.2) :=
    measurable_snd.comp measurable_fst
  exact ((measurable_drift_joint i).comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (hx.add hs))).mul
    ((measurable_signalWeight i k).comp ((measurable_snd.comp
      (measurable_fst.comp measurable_fst)).prodMk hs))

/-- The shell signal is measurable on the whole sample space. -/
theorem measurable_shellSignal (i : Fin d) (T k : ℝ) :
    Measurable (shellSignal i T k) := by
  let f := signalIntegrand i k
  have hf := measurable_signalIntegrand i k
  let N := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have hinner : Measurable (fun p : (ShellSequence d × ℝ) × Vec d => ∫ w, f (p,w) ∂N) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := N)).measurable
  let M := Measure.pi (fun _ : Fin d => gaussianReal 0 2)
  have houter : Measurable (fun p : ShellSequence d × ℝ => ∫ x, ∫ w, f ((p,x),w) ∂N ∂M) :=
    (hinner.stronglyMeasurable.integral_prod_right' (ν := M)).measurable
  have htime := (houter.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) T))).measurable
  convert htime using 1
  funext j
  unfold shellSignal heat
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  simp only [zero_add]
  have htwo : (2 * (1 : ℝ).toNNReal) = (2 : ℝ≥0) := by norm_num
  rw [htwo]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussian_pi_eq_map, integral_map]
  · rfl
  · fun_prop
  · apply Measurable.aestronglyMeasurable
    exact ((measurable_drift_joint i).comp (measurable_const.prodMk
      (measurable_const.add measurable_id))).mul
        ((measurable_signalWeight i k).comp (measurable_const.prodMk measurable_id))

end SpontaneousStochasticity.Sharp.Spectrum
