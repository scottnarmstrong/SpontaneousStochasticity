module

public import SpontaneousStochasticity.Stopped.Observation
import MarkovProcess.Path.ExitTimeShift
import MarkovProcess.Path.Stopping
import MarkovProcess.Trajectory.ExpectedExitTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The discounted occupation before and after a fixed observation time -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

theorem integrableOn_stopped_discount_exp {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ => Real.exp (-lam * r)) (Ici 0) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0)

theorem measurable_occupationIntegral_stopped {Q : Set (Vec d)} (hQ : IsOpen Q)
    (lam : ℝ) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (Viscous.occupationIntegral Q lam f) := by
  change Measurable (fun w => Viscous.occupationIntegral Q lam f w)
  simp_rw [occupationIntegral_eq_stoppedObservation]
  have h : Measurable (fun p : ContinuousPath (Vec d) × ℝ =>
      Real.exp (-lam * p.2) * stoppedObservation Q f p.2.toNNReal p.1) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp measurable_snd).mul
      ((measurable_stoppedObservation_joint hQ hf).comp
        (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici 0))).measurable

theorem norm_occupationIntegral_stopped_le {Q : Set (Vec d)} {lam : ℝ} (hlam : 0 < lam)
    {f : Vec d → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x, ‖f x‖ ≤ b)
    (w : ContinuousPath (Vec d)) :
    ‖Viscous.occupationIntegral Q lam f w‖ ≤ b * lam⁻¹ := by
  rw [occupationIntegral_eq_stoppedObservation]
  have hE := integrableOn_stopped_discount_exp hlam
  calc
    _ ≤ ∫ r in Ici (0 : ℝ), Real.exp (-lam * r) * b := by
      apply norm_integral_le_of_norm_le (hE.mul_const b)
      exact Eventually.of_forall fun r => by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (norm_stoppedObservation_le hb hf _ _) (Real.exp_pos _).le
    _ = b * lam⁻¹ := by
      rw [integral_mul_const, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos hlam)]
      simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div, mul_comm]

/-- The portion of the discounted occupation observed before a deterministic horizon. -/
@[expose] def stoppedPastOccupation (Q : Set (Vec d)) (lam : ℝ) (f : Vec d → ℝ)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ℝ :=
  ∫ r in Ico (0 : ℝ) (t : ℝ), Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w

private theorem stoppedObservation_stoppedPath {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : Vec d → ℝ) (w : ContinuousPath (Vec d)) {s t : ℝ≥0} (hst : s ≤ t) :
    stoppedObservation Q f s (ContinuousPath.stoppedPath t w) = stoppedObservation Q f s w := by
  unfold stoppedObservation
  have he : (↑s : ℝ≥0∞) < ContinuousPath.exitTime Q (ContinuousPath.stoppedPath t w) ↔
      (↑s : ℝ≥0∞) < ContinuousPath.exitTime Q w := by
    simp only [← not_le, ContinuousPath.exitTime_le_iff_mem_hitsSetBy Q hQ]
    apply not_congr
    change (∃ r : Iic s, ContinuousPath.stoppedPath t w r ∉ Q) ↔ (∃ r : Iic s, w r ∉ Q)
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, by simpa only [ContinuousPath.stoppedPath_apply_of_le t w r (r.2.trans hst)] using hr⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by simpa only [ContinuousPath.stoppedPath_apply_of_le t w r (r.2.trans hst)] using hr⟩
  simp only [he, ContinuousPath.stoppedPath_apply_of_le _ _ _ hst]

private theorem stopped_measurable_prefix (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t,
      borel (ContinuousPath (Vec d))] (ContinuousPath.stoppedPath t) := by
  rw [measurable_iff_comap_le]
  conv_lhs => rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  conv_lhs => rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := Vec d)]
  exact ((ContinuousPath.measurable_coordinateProcess_canonicalFiltration (min s t)).mono
    (ContinuousPath.canonicalFiltration.mono (min_le_right s t)) le_rfl).comap_le

theorem measurable_stoppedPastOccupation {Q : Set (Vec d)} (hQ : IsOpen Q)
    (lam : ℝ) {f : Vec d → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t, _]
      (stoppedPastOccupation Q lam f t) := by
  have h : Measurable (fun p : ContinuousPath (Vec d) × ℝ =>
      Real.exp (-lam * p.2) * stoppedObservation Q f p.2.toNNReal p.1) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp measurable_snd).mul
      ((measurable_stoppedObservation_joint hQ hf).comp
        (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hb : Measurable (stoppedPastOccupation Q lam f t) :=
    (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ico 0 (t : ℝ)))).measurable
  have hm := hb.comp (stopped_measurable_prefix (d := d) t)
  have heq : stoppedPastOccupation Q lam f t ∘ ContinuousPath.stoppedPath t =
      stoppedPastOccupation Q lam f t := by
    funext w
    apply setIntegral_congr_fun measurableSet_Ico
    intro r hr
    have hrt : r.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2.le
    exact congrArg (Real.exp (-lam * r) * ·) (stoppedObservation_stoppedPath hQ f w hrt)
  rwa [heq] at hm

theorem stoppedPastOccupation_eq_interval (Q : Set (Vec d)) (lam : ℝ)
    (f : Vec d → ℝ) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    stoppedPastOccupation Q lam f t w =
      ∫ r in (0 : ℝ)..(ContinuousPath.exitTimeTrunc Q t w : ℝ),
        Real.exp (-lam * r) * f (w r.toNNReal) := by
  let A := {r : ℝ | (↑r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  let g (r : ℝ) := Real.exp (-lam * r) * f (w r.toNNReal)
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const
  have heq : A ∩ Ico 0 (t : ℝ) = Ico 0 (ContinuousPath.exitTimeTrunc Q t w : ℝ) := by
    ext r
    change ((↑r.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q w ∧ 0 ≤ r ∧ r < (t : ℝ)) ↔
      0 ≤ r ∧ r < (ContinuousPath.exitTimeTrunc Q t w : ℝ)
    rw [and_left_comm]
    apply and_congr_right
    intro hr
    have hcoe (a : ℝ≥0) : r < (a : ℝ) ↔ (↑r.toNNReal : ℝ≥0∞) < a := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]
    rw [hcoe, hcoe, ContinuousPath.coe_exitTimeTrunc_ennreal, lt_min_iff]
  have hg (r : ℝ) : Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w =
      A.indicator g r := by
    by_cases hr : r ∈ A
    · rw [indicator_of_mem hr]
      exact congrArg (Real.exp (-lam * r) * ·) (ite_eq_left hr)
    · rw [indicator_of_notMem hr]
      change Real.exp (-lam * r) * (if r ∈ A then _ else _) = _
      rw [ite_eq_right hr, mul_zero]
  unfold stoppedPastOccupation
  simp_rw [hg]
  rw [integral_indicator hA, Measure.restrict_restrict hA, heq,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le NNReal.zero_le_coe]

theorem stoppedPotentialProcess_eq_past {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} {u f : C(Vec d, ℝ)} (hu : ∀ x ∉ (Q : Set (Vec d)), u x = 0)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    stoppedPotentialProcess Q lam u f t w =
      Real.exp (-lam * (t : ℝ)) * stoppedObservation Q u t w +
        stoppedPastOccupation Q lam f t w := by
  rw [stoppedPotentialProcess_eq_observation hu, stoppedPastOccupation_eq_interval]

/-- Translate a future occupation integral to elapsed time measured from the horizon. -/
theorem occupationIntegral_eq_past_add_future {Q : Set (Vec d)} (hQ : IsOpen Q)
    {lam : ℝ} (hlam : 0 < lam) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ y, ‖f y‖ ≤ b)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    Viscous.occupationIntegral Q lam f w = stoppedPastOccupation Q lam f t w +
      Real.exp (-lam * (t : ℝ)) *
        ∫ r in Ici (0 : ℝ), Real.exp (-lam * r) * stoppedObservation Q f (t + r.toNNReal) w := by
  let g (r : ℝ) := Real.exp (-lam * r) * stoppedObservation Q f r.toNNReal w
  have hg : IntegrableOn g (Ici 0) := integrable_stopped_discount hQ hlam hf hb hfb w
  have hsplit := intervalIntegral.integral_Ici_sub_Ici hg (b := (t : ℝ)) NNReal.zero_le_coe
  rw [occupationIntegral_eq_stoppedObservation]
  change (∫ r in Ici 0, g r) = (∫ r in Ico 0 (t : ℝ), g r) + _
  rw [← hsplit]
  suffices (∫ r in Ici (t : ℝ), g r) =
      Real.exp (-lam * (t : ℝ)) *
        ∫ r in Ici (0 : ℝ), Real.exp (-lam * r) * stoppedObservation Q f (t + r.toNNReal) w by
    rw [← this]
    ring
  have hmap := (measurePreserving_add_left (volume : Measure ℝ) (t : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (t : ℝ)).measurableEmbedding g (Ici (t : ℝ))
  have hpre : (fun r : ℝ => (t : ℝ) + r) ⁻¹' Ici (t : ℝ) = Ici 0 := by
    ext r
    change (t : ℝ) ≤ (t : ℝ) + r ↔ 0 ≤ r
    exact le_add_iff_nonneg_right _
  rw [hpre] at hmap
  rw [← hmap, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ici
  intro r hr
  have htime : ((t : ℝ) + r).toNNReal = t + r.toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (add_nonneg NNReal.zero_le_coe hr), Real.coe_toNNReal _ hr]
  change Real.exp (-lam * ((t : ℝ) + r)) * stoppedObservation Q f _ w = _
  rw [htime, mul_add, Real.exp_add, mul_assoc]

/-- Strict survival is preserved when a path is shifted before its first exit. -/
theorem stoppedObservation_add {Q : Set (Vec d)} (f : Vec d → ℝ) (t r : ℝ≥0)
    (w : ContinuousPath (Vec d)) :
    stoppedObservation Q f (t + r) w =
      if (t : ℝ≥0∞) < ContinuousPath.exitTime Q w then
        stoppedObservation Q f r (ContinuousPath.shift t w) else 0 := by
  simp only [stoppedObservation, ContinuousPath.coe_add_lt_exitTime_iff,
    ContinuousPath.shift_apply, ite_and]

end

end SpontaneousStochasticity.Stopped
