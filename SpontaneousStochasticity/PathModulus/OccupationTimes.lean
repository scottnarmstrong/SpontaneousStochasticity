module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Deterministic times outside a set of zero discounted occupation -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- Zero expected discounted occupation forces the time marginal to give zero
mass to the set at almost every nonnegative time. -/
theorem ae_measure_coordinate_eq_zero_of_discounted_occupation {d : ℕ}
    (Q : PathLaw d) (Z : Set (Vec d)) (hZ : MeasurableSet Z)
    (h : (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
        ∂Q.toMeasure) = 0) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), Q.toMeasure {w | w t.toNNReal ∈ Z} = 0 := by
  let μ := Q.toMeasure
  let f (w : ContinuousPath (Vec d)) (t : ℝ) :=
    ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal)
  have he : Continuous (fun p : ContinuousPath (Vec d) × ℝ => p.1 p.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hf : Measurable (Function.uncurry f) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp continuous_snd.neg).measurable).mul
      ((measurable_const.indicator hZ).comp he.measurable)
  change (∫⁻ w, ∫⁻ t in Ici (0 : ℝ), f w t ∂volume ∂μ) = 0 at h
  rw [lintegral_lintegral_swap hf.aemeasurable] at h
  have hm : Measurable (fun t => ∫⁻ w, f w t ∂μ) := hf.lintegral_prod_left
  filter_upwards [(lintegral_eq_zero_iff hm).mp h] with t ht
  have htpos : ENNReal.ofReal (Real.exp (-t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have heval := (ContinuousPath.continuous_eval (alpha := Vec d) t.toNNReal).measurable
  have hi : (∫⁻ w, f w t ∂μ) =
      ENNReal.ofReal (Real.exp (-t)) * μ (ContinuousPath.eval t.toNNReal ⁻¹' Z) := by
    have hcomp (w : ContinuousPath (Vec d)) :
        Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal) =
          (ContinuousPath.eval t.toNNReal ⁻¹' Z).indicator 1 w := by
      by_cases hw : w t.toNNReal ∈ Z
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ ContinuousPath.eval t.toNNReal ⁻¹' Z from hw)]
        rfl
      · rw [indicator_of_notMem hw,
          indicator_of_notMem (show w ∉ ContinuousPath.eval t.toNNReal ⁻¹' Z from hw)]
    simp only [f, hcomp]
    have hb : Measurable ((ContinuousPath.eval t.toNNReal ⁻¹' Z).indicator
        (1 : ContinuousPath (Vec d) → ℝ≥0∞)) := measurable_const.indicator (heval hZ)
    rw [lintegral_const_mul _ hb, lintegral_indicator_one (heval hZ)]
  change (∫⁻ w, f w t ∂μ) = 0 at ht
  rw [hi, mul_eq_zero] at ht
  exact ht.resolve_left htpos

/-- There are deterministic positive times arbitrarily close to zero whose
marginals avoid a set of zero discounted occupation. -/
theorem exists_measure_coordinate_eq_zero_of_discounted_occupation {d : ℕ}
    (Q : PathLaw d) (Z : Set (Vec d)) (hZ : MeasurableSet Z)
    (h : (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
        ∂Q.toMeasure) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) ≤ b ∧ Q.toMeasure {w | w s ∈ Z} = 0 := by
  have hAe := ae_measure_coordinate_eq_zero_of_discounted_occupation Q Z hZ h
  have hLeb := (ae_restrict_iff' measurableSet_Ici).mp hAe
  have hVol : volume (Ioc (0 : ℝ) b) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  by_contra! hnone
  apply hVol
  apply compl_mem_ae_iff.mp
  filter_upwards [hLeb] with t ht ht'
  have hmem : t ∈ Ioc (0 : ℝ) b := ht'
  have hpos : 0 < t := hmem.1
  exact hnone t.toNNReal (Real.toNNReal_pos.mpr hpos)
    (by simpa only [Real.coe_toNNReal _ hpos.le] using hmem.2) (ht hpos.le)

end SpontaneousStochasticity.PathModulus
