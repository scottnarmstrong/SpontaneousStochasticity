module

public import SpontaneousStochasticity.Stopped.Occupation
public import Mathlib.Probability.Martingale.Basic
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The terminal value of the discounted stopped martingale -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

theorem stopped_occupation_split {Q : Set (Vec d)} (hQ : IsOpen Q)
    {lam : ℝ} (hlam : 0 < lam) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ y, ‖f y‖ ≤ b)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    Viscous.occupationIntegral Q lam f w = stoppedPastOccupation Q lam f t w +
      Real.exp (-lam * (t : ℝ)) *
        if (t : ℝ≥0∞) < ContinuousPath.exitTime Q w then
          Viscous.occupationIntegral Q lam f (ContinuousPath.shift t w) else 0 := by
  rw [occupationIntegral_eq_past_add_future hQ hlam hf hb hfb t w]
  simp_rw [stoppedObservation_add]
  by_cases ht : (t : ℝ≥0∞) < ContinuousPath.exitTime Q w
  · simp only [ite_eq_left ht, ← occupationIntegral_eq_stoppedObservation]
  · simp only [ite_eq_right ht, mul_zero, integral_zero]

theorem stoppedPotentialProcess_adapted {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} {u f : C(Vec d, ℝ)} (hu : ∀ y ∉ (Q : Set (Vec d)), u y = 0) :
    StronglyAdapted ContinuousPath.canonicalFiltration (stoppedPotentialProcess Q lam u f) := by
  intro t
  apply Measurable.stronglyMeasurable
  change Measurable[ContinuousPath.canonicalFiltration t, _]
    (fun w => stoppedPotentialProcess Q lam u f t w)
  simp_rw [stoppedPotentialProcess_eq_past hu]
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
      {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime Q w} :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration (Q : Set (Vec d)) Q.isOpen t
  have hv : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t, _]
      (fun w : ContinuousPath (Vec d) => u (w t)) :=
    u.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t)
  have hs : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t, _]
      (stoppedObservation Q u t) :=
    Measurable.ite hS hv measurable_const
  exact (measurable_const.mul hs).add (measurable_stoppedPastOccupation Q.isOpen lam f.continuous.measurable t)

private theorem stopped_error_le {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) {u f : C(Vec d, ℝ)}
    (hu : ∀ y ∉ (Q : Set (Vec d)), u y = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hua : ∀ y, ‖u y‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    ‖stoppedPotentialProcess Q lam u f t w - Viscous.occupationIntegral Q lam f w‖ ≤
      Real.exp (-lam * (t : ℝ)) * (a + b * lam⁻¹) := by
  rw [stoppedPotentialProcess_eq_past hu,
    stopped_occupation_split Q.isOpen hlam f.continuous.measurable hb hfb t w]
  let e := Real.exp (-lam * (t : ℝ))
  let p := stoppedPastOccupation Q lam f t w
  let v := stoppedObservation Q u t w
  let Y := if (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w then
    Viscous.occupationIntegral Q lam f (ContinuousPath.shift t w) else 0
  change ‖e * v + p - (p + e * Y)‖ ≤ e * _
  rw [show e * v + p - (p + e * Y) = e * (v - Y) by ring, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_stoppedObservation_le ha hua _ _) ?_)) (Real.exp_pos _).le
  unfold Y
  split
  · exact norm_occupationIntegral_stopped_le hlam hb hfb _
  · rw [norm_zero]
    positivity

private theorem stopped_discount_tendsto_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hlam)).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id))

private theorem stopped_error_tendsto {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) {u f : C(Vec d, ℝ)} (hu : ∀ y ∉ (Q : Set (Vec d)), u y = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hua : ∀ y, ‖u y‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b)
    (w : ContinuousPath (Vec d)) :
    Tendsto (fun t => stoppedPotentialProcess Q lam u f t w) atTop
      (𝓝 (Viscous.occupationIntegral Q lam f w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (stopped_discount_tendsto_zero hlam).mul_const (a + b * lam⁻¹)
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => stopped_error_le hlam hu ha hb hua hfb t w) h

/-- A stopped-test martingale has the discounted occupation as its pointwise and L¹
terminal value. At every fixed time it is the conditional expectation of that value. -/
theorem stopped_martingale_terminal {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) {u f : C(Vec d, ℝ)} (hu : ∀ y ∉ (Q : Set (Vec d)), u y = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hua : ∀ y, ‖u y‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b)
    (law : PathLaw d)
    (hm : Martingale (stoppedPotentialProcess Q lam u f) ContinuousPath.canonicalFiltration
      law.toMeasure) :
    let Y := Viscous.occupationIntegral Q lam f
    (∀ w, Tendsto (fun t => stoppedPotentialProcess Q lam u f t w) atTop (𝓝 (Y w))) ∧
    Tendsto (fun t => ∫ w, ‖stoppedPotentialProcess Q lam u f t w - Y w‖ ∂law.toMeasure)
      atTop (𝓝 0) ∧
    ∀ t, stoppedPotentialProcess Q lam u f t =ᵐ[law.toMeasure]
      law.toMeasure[Y | ContinuousPath.canonicalFiltration t] := by
  let Y := Viscous.occupationIntegral Q lam f
  let μ := law.toMeasure
  let X := stoppedPotentialProcess Q lam u f
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  have hy_meas := measurable_occupationIntegral_stopped Q.isOpen lam f.continuous.measurable
  have hy_bound := norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d))) hlam hb hfb
  have hY : Integrable Y μ :=
    Integrable.of_bound hy_meas.aestronglyMeasurable (b * lam⁻¹) (ae_of_all _ hy_bound)
  have hpoint : ∀ w, Tendsto (fun t => X t w) atTop (𝓝 (Y w)) :=
    stopped_error_tendsto hlam hu ha hb hua hfb
  have herror (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ‖X t w - Y w‖ ≤ a + b * lam⁻¹ := by
    refine (stopped_error_le hlam hu ha hb hua hfb t w).trans ?_
    have he : Real.exp (-lam * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) NNReal.zero_le_coe)
    calc
      _ ≤ 1 * (a + b * lam⁻¹) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := one_mul _
  have hx_bound (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ‖X t w‖ ≤ a + b * lam⁻¹ + b * lam⁻¹ := by
    calc
      _ = ‖(X t w - Y w) + Y w‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (herror t w) (hy_bound w))
  refine ⟨hpoint, ?_, ?_⟩
  · have hlim : ∀ w, Tendsto (fun t => ‖X t w - Y w‖) atTop (𝓝 0) :=
      fun w => tendsto_iff_norm_sub_tendsto_zero.mp (hpoint w)
    have h := tendsto_integral_filter_of_norm_le_const
      (μ := μ) (F := fun t w => ‖X t w - Y w‖) (f := fun _ => 0)
      (Eventually.of_forall fun t => ((hm.integrable t).aestronglyMeasurable.sub hY.aestronglyMeasurable).norm)
      ⟨a + b * lam⁻¹, Eventually.of_forall fun t => ae_of_all _ fun w =>
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le (herror t w)⟩ (ae_of_all _ hlim)
    simpa only [integral_zero] using h
  · intro t
    refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hY
      (fun _ _ _ => (hm.integrable t).integrableOn) ?_ (hm.stronglyMeasurable t).aestronglyMeasurable
    intro B hB _
    have hlim := tendsto_integral_filter_of_norm_le_const (μ := μ.restrict B)
      (Eventually.of_forall fun t => (hm.integrable t).aestronglyMeasurable.restrict)
      ⟨_, Eventually.of_forall fun t => ae_of_all _ (hx_bound t)⟩ (ae_of_all _ hpoint)
    have hconst : Tendsto (fun s => ∫ w in B, X s w ∂μ) atTop (𝓝 (∫ w in B, X t w ∂μ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with s hst
      exact hm.setIntegral_eq hst hB
    exact tendsto_nhds_unique hconst hlim

end

end SpontaneousStochasticity.Stopped
