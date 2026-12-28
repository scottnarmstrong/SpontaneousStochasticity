module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Deterministic restart under a change of coordinates and clock -/

public section

namespace SpontaneousStochasticity.Deductions.Covariance

open Homogenization MarkovProcess MeasureTheory PathResults Scale Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

theorem affinePath_eval (z : Vec d) (s : ℝ) (T : ℝ≥0)
    (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    affinePullbackPath z s T w t = s⁻¹ • (w (T * t) - z) := rfl

private theorem affinePath_past (z : Vec d) (s : ℝ) (T t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration (T * t),
      ContinuousPath.canonicalFiltration t] (affinePullbackPath z s T) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (affinePullbackPath z s T)
    (⨆ u : Iic t, MeasurableSpace.comap
      (ContinuousPath.coordinateProcess (alpha := Vec d) u.1) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  have h := (ContinuousPath.measurable_coordinateProcess_canonicalFiltration
    (alpha := Vec d) (T * u.1)).mono
      (ContinuousPath.canonicalFiltration.mono (mul_le_mul_of_nonneg_left u.2 (by positivity : 0 ≤ T))) le_rfl
  exact ((continuous_const_smul s⁻¹).comp (continuous_id.sub continuous_const)).measurable.comp h

private theorem affinePath_shift (z : Vec d) (s : ℝ) (T t : ℝ≥0) :
    ContinuousPath.shift t ∘ affinePullbackPath z s T =
      affinePullbackPath z s T ∘ ContinuousPath.shift (T * t) := by
  funext w
  ext u
  simp only [Function.comp_apply, ContinuousPath.shift_apply, affinePath_eval, mul_add]

private theorem affine_cancel (z : Vec d) {s : ℝ} (hs : s ≠ 0) (x : Vec d) :
    z + s • (s⁻¹ • (x - z)) = x := by
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul, add_comm, sub_add_cancel]

/-- Affine coordinate changes with a deterministic clock preserve Markov families. -/
theorem affine_markovFamily {L : Family d} (hL : markovFamily L)
    (z : Vec d) {s : ℝ} (hs : s ≠ 0) (T : ℝ≥0) :
    markovFamily (fun x => (L (z + s • x)).map (affinePullbackPath z s T)) := by
  let P := affinePullbackPath z s T
  have hP : Measurable P := (continuous_affinePullbackPath z s T).measurable
  have hmap : Measurable (fun μ : PathLaw d => μ.map P) := by
    apply Measurable.subtype_mk
    exact (Measure.measurable_map P hP).comp measurable_subtype_coe
  refine ⟨hmap.comp (hL.1.comp
    (continuous_const.add (continuous_const_smul s)).measurable), ?_, ?_⟩
  · intro x
    rw [ProbabilityMeasure.toMeasure_map]
    have hstart : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
      (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
    rw [Measure.map_apply (f := affinePullbackPath z s T) hP hstart]
    have he : P ⁻¹' {w | w 0 = x} = {w | w 0 = z + s • x} := by
      ext w
      change s⁻¹ • (w (T * 0) - z) = x ↔ w 0 = z + s • x
      rw [mul_zero]
      constructor
      · intro h
        rw [← h, affine_cancel z hs]
      · intro h
        rw [h, add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [he]
    exact hL.2.1 _
  · intro x t A hA
    let μ := (L (z + s • x)).toMeasure
    have hAB : MeasurableSet A := ContinuousPath.canonicalFiltration.le t _ hA
    have hpre := affinePath_past z s T t hA
    let ρ := μ.restrict (P ⁻¹' A)
    have hrest := hL.2.2 (z + s • x) (T * t) (P ⁻¹' A) hpre
    change ρ.map (ContinuousPath.shift (T * t)) =
      ρ.bind (fun w => (L (w (T * t))).toMeasure) at hrest
    change (((L (z + s • x)).map P).toMeasure.restrict A).map (ContinuousPath.shift t) = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.restrict_map hP hAB]
    change (ρ.map P).map (ContinuousPath.shift t) =
      (ρ.map P).bind (fun w => ((L (z + s • w t)).map P).toMeasure)
    have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
    have hshift' := ContinuousPath.measurable_shift_fixed (alpha := Vec d) (T * t)
    rw [Measure.map_map hshift hP, affinePath_shift z s T t,
      ← Measure.map_map hP hshift', hrest]
    ext B hB
    rw [Measure.map_apply hP hB, Measure.bind_apply (hP hB), Measure.bind_apply hB]
    · rw [lintegral_map]
      · congr 1
        funext w
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hP hB]
        congr 2
        exact congrArg L (affine_cancel z hs (w (T * t))).symm
      · exact (Measure.measurable_coe hB).comp
          (measurable_subtype_coe.comp (hmap.comp (hL.1.comp
            ((continuous_const.add (continuous_const_smul s)).comp
              (ContinuousPath.continuous_eval t)).measurable)))
      · exact hP
    · exact (measurable_subtype_coe.comp (hmap.comp (hL.1.comp
        ((continuous_const.add (continuous_const_smul s)).comp
          (ContinuousPath.continuous_eval t)).measurable))).aemeasurable
    · exact (measurable_subtype_coe.comp (hL.1.comp
        (ContinuousPath.continuous_eval (T * t)).measurable)).aemeasurable

end
end SpontaneousStochasticity.Deductions.Covariance
