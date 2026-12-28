module

public import SpontaneousStochasticity.Deductions.Approximation.Bounds
public import SpontaneousStochasticity.Classical.Tightness
import all SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Deterministic restart on a time mesh with random spatial centers -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

open SpontaneousStochasticity.Classical (openCube_eq_supBall pathModulus)

variable {V : ℕ → Family d}

theorem ExitBounds.far (h : ExitBounds (d := d) V) : farField V := by
  intro R hR T hT
  apply tendsto_order.mpr
  refine ⟨fun _ ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro ε hε
  obtain ⟨e, _, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he' := ENNReal.ofReal_pos.mp he
  have hn := tendsto_norm_cocompact_atTop (E := Vec d)
  filter_upwards [hn.eventually (h.large hT he'), hn.eventually_ge_atTop (2 * R)] with x hx hsize
  refine lt_of_le_of_lt (limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall ?_)) heε
  intro n
  have hr : 0 < ‖x‖ := by linarith
  have hx' : x ∈ openCube x (‖x‖/3) := by
    rw [openCube_eq_supBall x (by positivity : 0 < ‖x‖/3), Metric.mem_ball, dist_self]
    positivity
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hx n x le_rfl x hx')))
  rintro w ⟨s, hs, hw⟩
  refine (ContinuousPath.exitTime_le_of_notMem _ w s ?_).trans (ENNReal.coe_le_coe.mpr hs)
  rw [openCube_eq_supBall x hr, Metric.mem_ball, dist_comm, dist_eq_norm]
  have hsmall := (norm_le_euclideanNorm (w s)).trans_lt hw
  linarith [norm_le_norm_sub_add x (w s)]

private def window (r : ℝ) (t : ℝ≥0) : Set (ContinuousPath (Vec d)) :=
  {w | ContinuousPath.exitTime (openCube (w 0) r) w ≤ (t : ℝ≥0∞)}

private theorem measurable_window {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    MeasurableSet (window (d := d) r t) := by
  let D (w : ContinuousPath (Vec d)) := w - ContinuousMap.const ℝ≥0 (w 0)
  have hc : Continuous D := ContinuousMap.continuous_of_continuous_uncurry D
    (continuous_eval.sub ((ContinuousPath.continuous_eval 0).comp continuous_fst))
  have ho (x : Vec d) : IsOpen (openCube x r) := by
    rw [openCube_eq_supBall _ hr]
    exact Metric.isOpen_ball
  have he : window (d := d) r t =
      D ⁻¹' {w | ContinuousPath.exitTime (openCube 0 r) w ≤ (t : ℝ≥0∞)} := by
    ext w
    change ContinuousPath.exitTime (openCube (w 0) r) w ≤ (t : ℝ≥0∞) ↔
      ContinuousPath.exitTime (openCube 0 r) (D w) ≤ (t : ℝ≥0∞)
    rw [ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (ho _),
      ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (ho _)]
    simp only [ContinuousPath.hitsSetBy, mem_ofPred, mem_compl_iff, openCube_eq_supBall _ hr,
      Metric.mem_ball, dist_eq_norm, D, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_zero]
  rw [he]
  exact hc.measurable (measurableSet_le (ContinuousPath.measurable_exitTime _ (ho _)) measurable_const)

private theorem restart {L : Family d} (hL : markovFamily L)
    (x : Vec d) (t u : ℝ≥0) (R : ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞}
    (hp : ∀ y : Vec d, ‖y‖ ≤ R → (L y).toMeasure
      {w | ContinuousPath.exitTime (openCube y r) w ≤ (u : ℝ≥0∞)} ≤ p) :
    (L x).toMeasure {w | ‖w t‖ ≤ R ∧ ContinuousPath.shift t w ∈ window r u} ≤ p := by
  let S := {w : ContinuousPath (Vec d) | ‖w t‖ ≤ R}
  have hm : MeasurableSet[ContinuousPath.canonicalFiltration t] S :=
    (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t)
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hS := ContinuousPath.canonicalFiltration.le _ _ hm
  let μ := (L x).toMeasure.restrict S
  have hB := measurable_window (d := d) hr u
  have hσ : Measurable (ContinuousPath.shift (alpha := Vec d) t) :=
    ContinuousPath.continuous_shift.measurable.comp (measurable_const.prodMk measurable_id)
  have hLm : Measurable (fun w : ContinuousPath (Vec d) => (L (w t)).toMeasure) :=
    measurable_subtype_coe.comp (hL.1.comp (continuous_eval_const t).measurable)
  change (L x).toMeasure (S ∩ ContinuousPath.shift t ⁻¹' window r u) ≤ p
  rw [inter_comm, ← Measure.restrict_apply (hσ hB), ← Measure.map_apply hσ hB,
    hL.2.2 x t S hm, Measure.bind_apply hB hLm.aemeasurable]
  refine le_trans (b := ∫⁻ _w, p ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem hS] with w hw
    refine le_trans (le_of_eq (measure_congr ?_)) (hp (w t) hw)
    have hstart : ∀ᵐ v ∂(L (w t)).toMeasure, v 0 = w t :=
      (mem_ae_iff_prob_eq_one (isClosed_eq (ContinuousPath.continuous_eval 0)
        continuous_const).measurableSet).mpr (hL.2.1 (w t))
    filter_upwards [hstart] with v hv
    simp only [window, mem_ofPred, hv]
  rw [lintegral_const]
  rw [Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

/-- A mesh of length δ with windows of length 2δ controls the path
modulus by restarting at the actual location at each mesh point. -/
theorem grid_bound {L : Family d} (hL : markovFamily L) (x : Vec d)
    {R r η : ℝ} (hR : 0 < R) (hr : 0 < r) (hη : Real.sqrt d * r ≤ η)
    (T δ : ℝ≥0) (hδ : 0 < δ) {p : ℝ≥0∞}
    (hp : ∀ y : Vec d, ‖y‖ ≤ R → (L y).toMeasure
      {w | ContinuousPath.exitTime (openCube y r) w ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞)} ≤ p) :
    (L x).toMeasure {w | η < pathModulus w T δ} ≤
      (L x).toMeasure {w | ContinuousPath.exitTime (openCube 0 R) w ≤ (T : ℝ≥0∞)} +
      ENNReal.ofReal ((T : ℝ) / δ + 1) * p := by
  let μ := (L x).toMeasure
  let N := ⌊(T : ℝ) / (δ : ℝ)⌋₊ + 1
  let a (i : Fin N) : ℝ≥0 := (i.val : ℝ≥0) * δ
  let E (i : Fin N) := {w : ContinuousPath (Vec d) |
    ‖w (a i)‖ ≤ R ∧ ContinuousPath.shift (a i) w ∈ window r (2*δ)}
  let F := {w : ContinuousPath (Vec d) |
    ContinuousPath.exitTime (openCube 0 R) w ≤ (T : ℝ≥0∞)}
  have hsub : {w | η < pathModulus w T δ} ⊆ F ∪ ⋃ i, E i := by
    intro w hw
    by_contra hn
    rw [mem_union, not_or, mem_iUnion, not_exists] at hn
    apply (not_lt_of_ge ((SpontaneousStochasticity.Classical.pathModulus_le_iff w T δ η).mpr ?_)) hw
    intro s t hst ht hts
    let i : Fin N := ⟨⌊(s : ℝ) / (δ : ℝ)⌋₊, Nat.lt_succ_of_le
      (Nat.floor_le_floor (div_le_div_of_nonneg_right (hst.trans ht) δ.2))⟩
    have hd : (0 : ℝ) < δ := hδ
    have hs : a i ≤ s := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have hnext : (s : ℝ) < (a i : ℝ) + (δ : ℝ) := by
      have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((s : ℝ) / (δ : ℝ)))
      rwa [add_mul, one_mul] at h
    have hend : t ≤ a i + 2 * δ := by
      have h := (tsub_le_iff_right.mp hts : t ≤ δ + s)
      exact_mod_cast (show (t : ℝ) ≤ (a i : ℝ) + 2 * (δ : ℝ) by
        linarith only [show (t : ℝ) ≤ (δ : ℝ) + (s : ℝ) from h, hnext])
    have hstay : (T : ℝ≥0∞) < ContinuousPath.exitTime (openCube 0 R) w := lt_of_not_ge hn.1
    have hcenter := ContinuousPath.mem_of_lt_exitTime _ w (a i)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hs.trans (hst.trans ht))) hstay)
    rw [openCube_eq_supBall _ hR, Metric.mem_ball, dist_zero_right] at hcenter
    have hh : ((2*δ : ℝ≥0) : ℝ≥0∞) <
        ContinuousPath.exitTime (openCube (w (a i)) r) (ContinuousPath.shift (a i) w) :=
      lt_of_not_ge fun h => hn.2 i ⟨by linarith, by simpa only [window, mem_ofPred, ContinuousPath.shift_apply, add_zero] using h⟩
    have hin (q : ℝ≥0) (hq : a i ≤ q) (hq' : q ≤ t) : w q ∈ openCube (w (a i)) r := by
      have hu : q - a i ≤ 2 * δ := tsub_le_iff_right.mpr (by rw [add_comm]; exact hq'.trans hend)
      have hh' := ContinuousPath.mem_of_lt_exitTime _ _ _ ((ENNReal.coe_le_coe.mpr hu).trans_lt hh)
      rwa [ContinuousPath.shift_apply, add_tsub_cancel_of_le hq] at hh'
    exact (Tight.tight_euclideanDist_le_cube_side hr (hin t (hs.trans hst) le_rfl)
      (hin s hs hst)).trans hη
  have hN : (N : ℝ≥0∞) ≤ ENNReal.ofReal ((T : ℝ) / (δ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast [N]
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le μ E).trans ((Finset.sum_le_sum
    (fun i _ => restart hL x (a i) (2*δ) R hr hp)).trans ?_)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (show (∑ _i : Fin N, p) ≤ ENNReal.ofReal ((T : ℝ) / δ + 1) * p by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_left hN p)

end SpontaneousStochasticity.Deductions.Approximation
