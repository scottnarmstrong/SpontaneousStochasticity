module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Splitting a killed test at the first time gap -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Pathtest
open scoped BoundedContinuousFunction NNReal ENNReal

noncomputable section

variable {d k : ℕ}

private abbrev gapMeasure := (volume : Measure ℝ).restrict (Ici 0)
private abbrev gapsMeasure (k : ℕ) := (volume : Measure (Fin k → ℝ)).restrict (Ici 0)

open Classical in
private def killedIntegrand (z : Vec d) (r : ℝ) (lam : Fin k → ℝ)
    (f : Fin k → openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) : ℝ :=
  if ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime (openCube z r) w then
    pathTestWeight lam s * ∏ i, extendCubeDatum (openCube z r) (f i) (w (pathTestTime s i))
  else 0

private theorem killedPathTest_eq_gaps (z : Vec d) (r : ℝ) (lam : Fin k → ℝ)
    (f : Fin k → openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    killedPathTest (openCube z r) lam f w = ∫ s, killedIntegrand z r lam f w s ∂gapsMeasure k := by
  simp only [killedPathTest, killedIntegrand, extendCubeDatum_apply,
    ContinuousPath.coordinateProcess]
  rfl

private theorem measurable_killedIntegrand (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : Fin k → ℝ) (f : Fin k → openCube z r →ᵇ ℝ) :
    Measurable (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦
      killedIntegrand z r lam f p.1 p.2) := by
  classical
  have ht : Continuous (fun s : Fin k → ℝ ↦ ∑ i, s i) := by fun_prop
  have he (i : Fin k) : Continuous (fun p : ContinuousPath (Vec d) × (Fin k → ℝ) ↦
      p.1 (pathTestTime p.2 i)) := by
    refine continuous_fst.eval ?_
    unfold pathTestTime
    fun_prop
  exact Measurable.ite (measurableSet_lt
    (ENNReal.measurable_ofReal.comp (ht.measurable.comp measurable_snd))
    ((ContinuousPath.measurable_exitTime _ hQ).comp measurable_fst))
    (((continuous_pathTestWeight lam).measurable.comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦
        (measurable_extendCubeDatum z r (f i)).comp (he i).measurable)) measurable_const

private theorem norm_killedIntegrand_le (z : Vec d) (r : ℝ) (lam : Fin k → ℝ)
    (f : Fin k → openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) :
    ‖killedIntegrand z r lam f w s‖ ≤ pathTestWeight lam s * ∏ i, ‖f i‖ := by
  unfold killedIntegrand
  split_ifs
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ pathTestWeight lam s from (Real.exp_pos _).le),
      Real.norm_eq_abs, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
        abs_extendCubeDatum_le_norm z r (f i) _) (Real.exp_pos _).le
  · exact (norm_zero (E := ℝ)).trans_le
      (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- The uniform signed-integral bound from the product of exponential weights. -/
theorem norm_viscousKilledPathTest_le (z : Vec d) (r : ℝ) (lam : Fin k → PositiveShift)
    (f : Fin k → openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    ‖killedPathTest (openCube z r) (fun i ↦ lam i) f w‖ ≤ ∏ i, ‖f i‖ / (lam i : ℝ) := by
  rw [killedPathTest_eq_gaps]
  calc
    _ ≤ ∫ s, pathTestWeight (fun i ↦ lam i) s * ∏ i, ‖f i‖ ∂gapsMeasure k :=
      norm_integral_le_of_norm_le
        ((integrableOn_pathTestWeight _ fun i ↦ (lam i).property).mul_const _)
        (Filter.Eventually.of_forall (norm_killedIntegrand_le z r _ f w))
    _ = _ := by
      rw [integral_mul_const, integral_pathTestWeight _ (fun i ↦ (lam i).property), Finset.prod_div_distrib,
        div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm]

private theorem pathTestTime_cons_zero (t : ℝ) (s : Fin k → ℝ) :
    pathTestTime (Fin.cons t s) 0 = t.toNNReal := by
  rw [pathTestTime, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

private theorem pathTestTime_cons_succ {t : ℝ} (ht : 0 ≤ t) {s : Fin k → ℝ}
    (hs : s ∈ Ici 0) (i : Fin k) :
    pathTestTime (Fin.cons t s) i.succ = t.toNNReal + pathTestTime s i := by
  unfold pathTestTime
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.zero_le, ite_true, Fin.succ_le_succ_iff]
  rw [← Finset.sum_filter, Real.toNNReal_add ht (Finset.sum_nonneg fun j _ ↦ hs j)]

open Classical in
private theorem killedIntegrand_cons (z : Vec d) (r : ℝ) (lam : Fin (k + 1) → ℝ)
    (f : Fin (k + 1) → openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d))
    {t : ℝ} (ht : 0 ≤ t) {s : Fin k → ℝ} (hs : s ∈ Ici 0) :
    killedIntegrand z r lam f w (Fin.cons t s) =
      (if ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w then
        Real.exp (-lam 0 * t) * extendCubeDatum (openCube z r) (f 0) (w t.toNNReal)
      else 0) *
        killedIntegrand z r (fun i ↦ lam i.succ) (fun i ↦ f i.succ)
          (ContinuousPath.shift t.toNNReal w) s := by
  have hsurv :
      ENNReal.ofReal (∑ i : Fin (k + 1), Fin.cons (α := fun _ ↦ ℝ) t s i) < ContinuousPath.exitTime (openCube z r) w ↔
      ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w ∧
        ENNReal.ofReal (∑ i, s i) <
          ContinuousPath.exitTime (openCube z r) (ContinuousPath.shift t.toNNReal w) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change ((Real.toNNReal (t + ∑ i, s i) : ℝ≥0) : ℝ≥0∞) < _ ↔ _
    rw [Real.toNNReal_add ht (Finset.sum_nonneg fun i _ ↦ hs i)]
    exact ContinuousPath.coe_add_lt_exitTime_iff _ _ _ _
  have hw : pathTestWeight lam (Fin.cons t s) =
      Real.exp (-lam 0 * t) * pathTestWeight (fun i ↦ lam i.succ) s := by
    rw [pathTestWeight, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_add, Real.exp_add, neg_mul, pathTestWeight]
  simp only [killedIntegrand, hsurv, hw, Fin.prod_univ_succ, pathTestTime_cons_zero,
    pathTestTime_cons_succ ht hs, ContinuousPath.shift_apply]
  split_ifs <;> first | (exfalso; tauto) | ring

private theorem gapsMeasure_pi (k : ℕ) :
    gapsMeasure k = Measure.pi (fun _ : Fin k ↦ gapMeasure) := by
  unfold gapsMeasure gapMeasure
  rw [show (Ici 0 : Set (Fin k → ℝ)) = univ.pi (fun _ ↦ Ici 0) by
    ext s
    simp only [mem_Ici, Pi.le_def, mem_univ_pi, Pi.zero_apply], volume_pi, Measure.restrict_pi_pi]

open Classical in
private def firstGapFactor (z : Vec d) (r : ℝ) (lam : ℝ)
    (f : openCube z r →ᵇ ℝ) (t : ℝ) (w : ContinuousPath (Vec d)) : ℝ :=
  if ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w then
    Real.exp (-lam * t) * extendCubeDatum (openCube z r) f (w t.toNNReal)
  else 0

private theorem measurable_firstGapFactor (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : ℝ) (f : openCube z r →ᵇ ℝ) :
    Measurable (fun p : ContinuousPath (Vec d) × ℝ ↦ firstGapFactor z r lam f p.2 p.1) := by
  classical
  have htime : Continuous (fun p : ContinuousPath (Vec d) × ℝ ↦ p.2.toNNReal) := by fun_prop
  exact Measurable.ite (measurableSet_lt
      (ENNReal.measurable_ofReal.comp measurable_snd)
      ((ContinuousPath.measurable_exitTime _ hQ).comp measurable_fst))
      ((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
        ((measurable_extendCubeDatum z r f).comp (continuous_fst.eval htime).measurable))
      measurable_const

private theorem killedPathTest_firstGap (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : Fin (k + 1) → PositiveShift) (f : Fin (k + 1) → openCube z r →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    killedPathTest (openCube z r) (fun i ↦ lam i) f w =
      ∫ t, firstGapFactor z r (lam 0) (f 0) t w *
        killedPathTest (openCube z r) (fun i ↦ lam i.succ) (fun i ↦ f i.succ)
          (ContinuousPath.shift t.toNNReal w) ∂gapMeasure := by
  let G := killedIntegrand z r (fun i ↦ lam i) f w
  have hm : Measurable G := (measurable_killedIntegrand z r hQ _ f).comp
    (measurable_const.prodMk measurable_id)
  have hi : Integrable G (gapsMeasure (k + 1)) :=
    ((integrableOn_pathTestWeight _ fun i ↦ (lam i).property).mul_const (∏ i, ‖f i‖)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall (norm_killedIntegrand_le z r _ f w))
  let μ : Fin (k + 1) → Measure ℝ := fun _ ↦ gapMeasure
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e (gapMeasure.prod (gapsMeasure k)) (gapsMeasure (k + 1)) := by
    rw [gapsMeasure_pi k, gapsMeasure_pi (k + 1)]
    exact (measurePreserving_piFinSuccAbove μ 0).symm
  have hcomp (p : ℝ × (Fin k → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [killedPathTest_eq_gaps, ← he.integral_comp']
  change (∫ p, (G ∘ e) p ∂(gapMeasure.prod (gapsMeasure k))) = _
  rw [integral_prod (G ∘ e) ((he.integrable_comp_emb e.measurableEmbedding).mpr hi)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
  rw [killedPathTest_eq_gaps, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
  change G (e (t, s)) = _
  rw [hcomp]
  exact killedIntegrand_cons z r _ f w ht hs

open Classical in
/-- Signed Fubini with the head gap outside the path expectation. -/
theorem integral_killedPathTest_firstGap (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : Fin (k + 1) → PositiveShift) (f : Fin (k + 1) → openCube z r →ᵇ ℝ)
    (P : PathLaw d) :
    (∫ w, killedPathTest (openCube z r) (fun i ↦ lam i) f w ∂P.toMeasure) =
      ∫ t in Ici 0, ∫ w,
        (if ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w then
          Real.exp (-((lam 0 : ℝ)) * t) * extendCubeDatum (openCube z r) (f 0) (w t.toNNReal) *
            killedPathTest (openCube z r) (fun i ↦ lam i.succ) (fun i ↦ f i.succ)
              (ContinuousPath.shift t.toNNReal w)
        else 0) ∂P.toMeasure := by
  let F (p : ContinuousPath (Vec d) × ℝ) :=
    firstGapFactor z r (lam 0) (f 0) p.2 p.1 *
      killedPathTest (openCube z r) (fun i ↦ lam i.succ) (fun i ↦ f i.succ)
        (ContinuousPath.shift p.2.toNNReal p.1)
  have htime : Continuous (fun p : ContinuousPath (Vec d) × ℝ ↦ p.2.toNNReal) :=
    by fun_prop
  have hshift := ContinuousPath.continuous_shift.comp (htime.prodMk continuous_fst)
  have hfac := measurable_firstGapFactor z r hQ (lam 0) (f 0)
  have hm : Measurable F := hfac.mul ((measurable_killedPathTest hQ _ _).comp hshift.measurable)
  let C := ∏ i : Fin k, ‖f i.succ‖ / (lam i.succ : ℝ)
  let B (t : ℝ) := Real.exp (-((lam 0 : ℝ)) * t) * (‖f 0‖ * C)
  have hB : Integrable B gapMeasure :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (lam 0).property) 0)).mul_const _
  have hbound (p : ContinuousPath (Vec d) × ℝ) : ‖F p‖ ≤ B p.2 := by
    have hC : 0 ≤ C := Finset.prod_nonneg fun i _ ↦
      div_nonneg (norm_nonneg _) (lam i.succ).property.le
    unfold F firstGapFactor B
    split_ifs
    · rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_extendCubeDatum_le_norm z r (f 0) _)
          (norm_viscousKilledPathTest_le z r _ _ _) (norm_nonneg _) (norm_nonneg _))
        (Real.exp_pos _).le
    · rw [zero_mul, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) hC)
  have hi : Integrable F (P.toMeasure.prod gapMeasure) := by
    have hb := (integrable_const (1 : ℝ) (μ := P.toMeasure)).mul_prod hB
    simp only [one_mul] at hb
    exact hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  simp_rw [killedPathTest_firstGap z r hQ lam f]
  change (∫ w, ∫ t, F (w, t) ∂gapMeasure ∂P.toMeasure) = _
  rw [← integral_prod F hi, integral_prod_symm F hi]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  apply integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [F, firstGapFactor]
  split_ifs <;> simp only [zero_mul]

/-- The empty killed test at a path started inside the open cube has value one. -/
theorem viscousKilledPathTest_empty (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : Fin 0 → ℝ) (f : Fin 0 → openCube z r →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) (hw : w 0 ∈ openCube z r) :
    killedPathTest (openCube z r) lam f w = 1 := by
  have he : (0 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w := by
    rw [← not_le, ← ENNReal.coe_zero, ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ hQ]
    rintro ⟨s, hs⟩
    have hzero : (s : NNReal) = 0 := le_antisymm s.property bot_le
    apply hs
    simpa only [hzero] using hw
  rw [killedPathTest_eq_gaps, gapsMeasure_pi]
  simp [killedIntegrand, pathTestWeight, he, Measure.pi_empty_univ, measureReal_def]

open Classical in
/-- Move the path expectation inside the one-step occupation integral. -/
theorem integral_viscous_cubeOccupation_swap (z : Vec d) (r : ℝ) (hQ : IsOpen (openCube z r))
    (lam : PositiveShift) (f : openCube z r →ᵇ ℝ) (P : PathLaw d) :
    (∫ w, cubeOccupation (openCube z r) lam f w ∂P.toMeasure) =
      ∫ t in Ici 0, ∫ w,
        (if ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w then
          Real.exp (-((lam : ℝ)) * t) * extendCubeDatum (openCube z r) f (w t.toNNReal)
        else 0) ∂P.toMeasure := by
  let G (p : ContinuousPath (Vec d) × ℝ) := firstGapFactor z r lam f p.2 p.1
  have hm : Measurable G := measurable_firstGapFactor z r hQ lam f
  let B (t : ℝ) := Real.exp (-((lam : ℝ)) * t) * ‖f‖
  have hB : Integrable B gapMeasure :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos lam.property) 0)).mul_const _
  have hi : Integrable G (P.toMeasure.prod gapMeasure) := by
    have hb := (integrable_const (1 : ℝ) (μ := P.toMeasure)).mul_prod hB
    simp only [one_mul] at hb
    refine hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    unfold G firstGapFactor B
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (abs_extendCubeDatum_le_norm z r f _) (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have he (w : ContinuousPath (Vec d)) :
      cubeOccupation (openCube z r) lam f w = ∫ t, G (w, t) ∂gapMeasure := by
    let S := {t : ℝ | ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w}
    have hS : MeasurableSet S := measurableSet_lt ENNReal.measurable_ofReal measurable_const
    have htimes : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w}
        = Ici 0 ∩ S := rfl
    change (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime (openCube z r) w},
      Real.exp (-((lam : ℝ)) * t) * extendCubeDatum (openCube z r) f (w t.toNNReal)) = _
    rw [htimes, inter_comm (Ici 0) S, ← Measure.restrict_restrict hS, ← integral_indicator hS]
    simp only [G, firstGapFactor, indicator, S, mem_ofPred_eq]
  simp_rw [he]
  rw [← integral_prod G hi, integral_prod_symm G hi]
  rfl

end

end SpontaneousStochasticity.Viscous
