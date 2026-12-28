module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Stopped.Terminal
import SpontaneousStochasticity.Stopped.Mixture
import MarkovProcess.Path.ExitTimeShift

/-! # Discounted occupation and deterministic-time restart

On paths still in the open set, restart replaces the remaining occupation
by its expectation from the current point. On all other paths the stopped
process already equals the terminal occupation.
-/

public section

namespace SpontaneousStochasticity.PathResults.Occupation

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Stopped TopologicalSpace Viscous
open scoped Distributions ENNReal NNReal

variable {d : ℕ} {L : Family d}

/-- Restart a bounded future observation on any event in the raw past. -/
theorem setIntegral_shift (hL : markovFamily L) (x : Vec d) (t : ℝ≥0)
    {A : Set (ContinuousPath (Vec d))} (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A)
    {Y : ContinuousPath (Vec d) → ℝ} (hY : Measurable Y) {c : ℝ} (hc : ∀ w, ‖Y w‖ ≤ c) :
    (∫ w in A, Y (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w in A, (∫ z, Y z ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let μ := (L x).toMeasure.restrict A
  have hm : Measurable (fun y => (L y).toMeasure) := measurable_subtype_coe.comp hL.1
  calc
    _ = ∫ z, Y z ∂μ.map (ContinuousPath.shift t) :=
      (integral_map (ContinuousPath.measurable_shift_fixed t).aemeasurable
        hY.aestronglyMeasurable).symm
    _ = ∫ z, Y z ∂μ.bind (fun w => (L (w t)).toMeasure) := by
      rw [show μ.map (ContinuousPath.shift t) = _ from hL.2.2 x t A hA]
    _ = _ := stopped_integral_bind L hm t μ hY hc

/-- Step 1 of Lemma 7.5. At every deterministic time the stopped process
is the conditional expectation of the occupation up to the first exit. -/
theorem stopped_eq_condExp (hL : markovFamily L) {Q : Opens (Vec d)}
    {a : ℝ} (ha : 0 < a) (f : 𝓓(Q, ℝ)) (v : C(Vec d, ℝ))
    (hv : ∀ y ∉ Q, v y = 0) (heq : EqOn (⇑v) (occupation L Q a f) (Q : Set (Vec d)))
    (x : Vec d) (t : ℝ≥0) :
    stoppedPotentialProcess Q a v ⟨⇑f, f.continuous⟩ t =ᵐ[(L x).toMeasure]
      (L x).toMeasure[occupationIntegral (Q : Set (Vec d)) a (⇑f) |
        ContinuousPath.canonicalFiltration t] := by
  let μ := (L x).toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let Y := occupationIntegral (Q : Set (Vec d)) a (⇑f)
  let X := stoppedPotentialProcess Q a v ⟨⇑f, f.continuous⟩
  obtain ⟨b, hfb⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hb := (norm_nonneg (f 0)).trans (hfb 0)
  have hYm : Measurable Y := measurable_occupationIntegral_stopped Q.isOpen a f.continuous.measurable
  have hYb : ∀ w, ‖Y w‖ ≤ b * a⁻¹ := norm_occupationIntegral_stopped_le ha hb hfb
  have hY : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable _ (ae_of_all _ hYb)
  have hvb (y : Vec d) : ‖v y‖ ≤ b * a⁻¹ := by
    by_cases hy : y ∈ (Q : Set (Vec d))
    · rw [heq hy, occupation]
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (ae_of_all (L y).toMeasure hYb)
    · rw [hv y hy, norm_zero]
      positivity
  let S := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hSF : MeasurableSet[F t] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration _ Q.isOpen t
  have hS : MeasurableSet S := F.le t S hSF
  let U := fun w : ContinuousPath (Vec d) => v (w t)
  let Z := Y ∘ ContinuousPath.shift t
  have hU : Integrable U μ := Integrable.of_bound
    (v.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess t)).aestronglyMeasurable
    _ (ae_of_all _ fun w => hvb (w t))
  have hZ : Integrable Z μ := Integrable.of_bound
    (hYm.comp (ContinuousPath.measurable_shift_fixed t)).aestronglyMeasurable
    _ (ae_of_all _ fun w => hYb (ContinuousPath.shift t w))
  let e := Real.exp (-a * (t : ℝ))
  have hdiff (w : ContinuousPath (Vec d)) :
      X t w = Y w + e * S.indicator (U - Z) w := by
    unfold X Y
    rw [stoppedPotentialProcess_eq_past hv,
      stopped_occupation_split Q.isOpen ha f.continuous.measurable hb hfb t w, stoppedObservation]
    by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
    · rw [indicator_of_mem (show w ∈ S from hw), ite_eq_left hw, ite_eq_left hw, Pi.sub_apply]
      simp only [U, Z, Function.comp_apply, Y, e, ContinuousMap.coe_mk]
      ring
    · rw [indicator_of_notMem (show w ∉ S from hw), ite_eq_right hw, ite_eq_right hw]
      simp
  have hD : Integrable (S.indicator (U - Z)) μ := (hU.sub hZ).indicator hS
  have hX : Integrable (X t) μ :=
    (hY.add (hD.const_mul e)).congr (ae_of_all _ fun w => (hdiff w).symm)
  have had : StronglyAdapted F X := stoppedPotentialProcess_adapted hv
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hY
    (fun _ _ _ => hX.integrableOn) ?_ (had t).aestronglyMeasurable
  intro B hB _
  have hSB : MeasurableSet[F t] (S ∩ B) := hSF.inter hB
  have hrestart : (∫ w in S ∩ B, U w ∂μ) = ∫ w in S ∩ B, Z w ∂μ := by
    refine Eq.trans ?_ (setIntegral_shift hL x t hSB hYm hYb).symm
    apply setIntegral_congr_fun (F.le t _ hSB)
    intro w hw
    exact heq (ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) w t hw.1)
  have hz : (∫ w in S ∩ B, (U - Z) w ∂μ) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hU.integrableOn hZ.integrableOn, hrestart, sub_self]
  calc
    _ = ∫ w in B, Y w + e * S.indicator (U - Z) w ∂μ :=
      setIntegral_congr_fun (F.le t _ hB) fun w _ => hdiff w
    _ = _ := by
      rw [integral_add hY.integrableOn (hD.const_mul e).integrableOn, integral_const_mul,
        integral_indicator hS, Measure.restrict_restrict hS, hz, mul_zero, add_zero]

/-- Lemma 7.5, Step 1, also used in Proposition 7.8. The stopped discounted
occupation process is a martingale for every starting point. -/
theorem occupationMartingale : occupationMartingaleStmt := by
  intro d _ L hL Q _ a ha f v hv heq x
  exact (martingale_condExp (occupationIntegral (Q : Set (Vec d)) a (⇑f))
    ContinuousPath.canonicalFiltration (L x).toMeasure).congr
      (stoppedPotentialProcess_adapted hv) fun t => (stopped_eq_condExp hL ha f v hv heq x t).symm

end SpontaneousStochasticity.PathResults.Occupation

namespace SpontaneousStochasticity.PathResults

export Occupation (occupationMartingale)

end SpontaneousStochasticity.PathResults
