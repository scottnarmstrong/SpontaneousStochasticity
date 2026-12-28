module

public import SpontaneousStochasticity.Goodexit.Restart
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Exit times from one good cube

The uniform mean upper bound gives geometric survival after deterministic
restarts. The mean lower bound gives positive survival from central starts
and hence a uniform contraction of the negative-exponential transform.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

variable {d : ℕ} {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}

private theorem setLIntegral_exit_restart
    (hM : IsStrongMarkovPathFamily L K) (U : Set (Vec d)) (hU : IsOpen U)
    (x : Vec d) (t : NNReal) (F : ContinuousPath (Vec d) → ℝ≥0∞) (hF : Measurable F) :
    let S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
    (∫⁻ w in S, F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫⁻ w in S, (∫⁻ v, F v ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  intro S
  let μ := (L x).toMeasure.restrict S
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU t
  have h := hM.2.2.2.2 x (fun _ => (t : WithTop NNReal)) (isStoppingTime_const _ _) S (by
    rw [IsStoppingTime.measurableSpace_const]
    exact hS)
  have he : μ.map (ContinuousPath.shift t) = μ.bind (fun w => (L (w t)).toMeasure) := by
    simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using h
  have hμ : Measurable (fun w : ContinuousPath (Vec d) => (L (w t)).toMeasure) :=
    measurable_subtype_coe.comp (hM.1.comp (ContinuousPath.measurable_coordinateProcess t))
  rw [← lintegral_map hF (ContinuousPath.measurable_shift_fixed t), he,
    Measure.lintegral_bind hμ.aemeasurable hF.aemeasurable]

private theorem exit_survival_le_mul (hM : IsStrongMarkovPathFamily L K)
    (U : Set (Vec d)) (hU : IsOpen U) (x : Vec d) (t s : NNReal) (q : ℝ≥0∞)
    (hs : ∀ y ∈ U, (L y).toMeasure {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w} ≤ q) :
    (L x).toMeasure {w | ((t + s : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U w} ≤
      q * (L x).toMeasure {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} := by
  let μ := (L x).toMeasure
  let S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  let A : Set (ContinuousPath (Vec d)) := {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}
  let F : ContinuousPath (Vec d) → ℝ≥0∞ := A.indicator fun _ => 1
  have hA : MeasurableSet A := ContinuousPath.measurableSet_lt_exitTime U hU s
  have hF : Measurable F := measurable_const.indicator hA
  have he : {w | ((t + s : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U w} =
      (ContinuousPath.shift t) ⁻¹' A ∩ S := by
    ext w
    exact (ContinuousPath.coe_add_lt_exitTime_iff U w t s).trans and_comm
  have hleft : μ {w | ((t + s : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U w} =
      ∫⁻ w in S, F (ContinuousPath.shift t w) ∂μ := by
    have hcomp : (fun w => F (ContinuousPath.shift t w)) =
        ((ContinuousPath.shift t) ⁻¹' A).indicator (1 : ContinuousPath (Vec d) → ℝ≥0∞) := by
      funext w
      by_cases hw : ContinuousPath.shift t w ∈ A
      · have hw' : w ∈ (ContinuousPath.shift t) ⁻¹' A := hw
        simp only [F, indicator_of_mem hw, indicator_of_mem hw', Pi.one_apply]
      · have hw' : w ∉ (ContinuousPath.shift t) ⁻¹' A := hw
        simp only [F, indicator_of_notMem hw, indicator_of_notMem hw']
    rw [he, hcomp, lintegral_indicator_one (hA.preimage (ContinuousPath.measurable_shift_fixed t)),
      Measure.restrict_apply (hA.preimage (ContinuousPath.measurable_shift_fixed t))]
  rw [hleft, setLIntegral_exit_restart hM U hU x t F hF]
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (ContinuousPath.measurableSet_lt_exitTime U hU t) ?_
  intro w hw
  change (∫⁻ v, A.indicator 1 v ∂(L (w t)).toMeasure) ≤ q
  rw [lintegral_indicator_one hA]
  exact hs (w t) (ContinuousPath.mem_of_lt_exitTime U w t hw)

private theorem exit_uniform_half_survival
    (U : Set (Vec d)) (hU : IsOpen U) (M : NNReal) (hM : 0 < M) (y : Vec d)
    (hmean : (∫⁻ w, ContinuousPath.exitTime U w ∂(L y).toMeasure) ≤ (M : ℝ≥0∞)) :
    (L y).toMeasure {w | ((2 * M : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U w} ≤ 1 / 2 := by
  let a := ((2 * M : NNReal) : ℝ≥0∞)
  have ha0 : a ≠ 0 := by
    dsimp only [a]
    exact ENNReal.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hM.ne')
  have haTop : a ≠ ⊤ := ENNReal.coe_ne_top
  have hbound := (mul_le_mul_right (measure_mono (μ := (L y).toMeasure)
    (show {w | a < ContinuousPath.exitTime U w} ⊆ {w | a ≤ ContinuousPath.exitTime U w}
      from fun w hw => show a ≤ ContinuousPath.exitTime U w from le_of_lt hw)) a).trans
    ((mul_meas_ge_le_lintegral (ContinuousPath.measurable_exitTime U hU) a).trans hmean)
  apply (ENNReal.mul_le_mul_iff_right ha0 haTop).mp
  refine hbound.trans ?_
  dsimp only [a]
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm 2 (M : ℝ≥0∞), mul_assoc]
  rw [div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- At time steps of twice the mean upper bound, the survival probability
drops by at least a factor of one half per restart. -/
theorem exit_survival_geometric
    (hStrong : IsStrongMarkovPathFamily L K) (U : Set (Vec d)) (hU : IsOpen U)
    (M : NNReal) (hM : 0 < M)
    (hmean : ∀ y ∈ U, (∫⁻ w, ContinuousPath.exitTime U w ∂(L y).toMeasure) ≤ (M : ℝ≥0∞))
    (x : Vec d) (k : ℕ) :
    (L x).toMeasure {w | (((k : NNReal) * (2 * M) : NNReal) : ℝ≥0∞) <
      ContinuousPath.exitTime U w} ≤ (1 / 2 : ℝ≥0∞) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
  | succ k ih =>
      have h := exit_survival_le_mul hStrong U hU x ((k : NNReal) * (2 * M)) (2 * M) (1 / 2)
        (fun y hy => exit_uniform_half_survival U hU M hM y (hmean y hy))
      simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ, mul_comm ((1 / 2 : ℝ≥0∞) ^ k)] using
        h.trans (mul_le_mul_right ih (1 / 2))

private theorem exit_mean_le_cutoff_add_survival (hStrong : IsStrongMarkovPathFamily L K)
    (U : Set (Vec d)) (hU : IsOpen U) (x : Vec d) (s M : NNReal)
    (hmean : ∀ y ∈ U, (∫⁻ w, ContinuousPath.exitTime U w ∂(L y).toMeasure) ≤ (M : ℝ≥0∞)) :
    (∫⁻ w, ContinuousPath.exitTime U w ∂(L x).toMeasure) ≤
      (s : ℝ≥0∞) + (M : ℝ≥0∞) * (L x).toMeasure {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w} := by
  let τ := ContinuousPath.exitTime U
  let S : Set (ContinuousPath (Vec d)) := {w | (s : ℝ≥0∞) < τ w}
  let μ := (L x).toMeasure
  have hS : MeasurableSet S := ContinuousPath.measurableSet_lt_exitTime U hU s
  have hτ : Measurable τ := ContinuousPath.measurable_exitTime U hU
  have hrest := setLIntegral_exit_restart hStrong U hU x s τ hτ
  have hbound : ∀ w, τ w ≤ (s : ℝ≥0∞) + S.indicator (fun w => τ (ContinuousPath.shift s w)) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw, add_comm, ContinuousPath.exitTime_shift_add U w s hw]
    · rw [indicator_of_notMem hw, add_zero]
      exact le_of_not_gt hw
  change (∫⁻ w, τ w ∂μ) ≤ _ + _ * μ S
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator hS, hrest]
  apply add_le_add_right
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hS fun w hw => hmean (w s)
    (ContinuousPath.mem_of_lt_exitTime U w s hw)

private theorem exit_discounted_add_survival_le_one (U : Set (Vec d)) (hU : IsOpen U)
    (x : Vec d) (s : NNReal) (lam : ℝ) (hlam : 0 ≤ lam) :
    let a := 1 - ENNReal.ofReal (Real.exp (-lam * (s : ℝ)))
    (∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime U) w ∂(L x).toMeasure) +
      a * (L x).toMeasure {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w} ≤ 1 := by
  intro a
  let τ := ContinuousPath.exitTime U
  let S : Set (ContinuousPath (Vec d)) := {w | (s : ℝ≥0∞) < τ w}
  let f := discountedStoppingWeight lam τ
  let μ := (L x).toMeasure
  have hS : MeasurableSet S := ContinuousPath.measurableSet_lt_exitTime U hU s
  have hweight : a + ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) = 1 :=
    tsub_add_cancel_of_le (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam) s.coe_nonneg)))
  have he : a * μ S = ∫⁻ w, S.indicator (fun _ => a) w ∂μ := by
    rw [lintegral_indicator hS, setLIntegral_const]
  change (∫⁻ w, f w ∂μ) + a * μ S ≤ 1
  rw [he, ← lintegral_add_right f (measurable_const.indicator hS), ← measure_univ (μ := μ),
    ← lintegral_one]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ S
  · rw [indicator_of_mem hw, add_comm, ← hweight]
    apply add_le_add_right
    by_cases ht : τ w < ⊤
    · rw [show f w = ENNReal.ofReal (Real.exp (-lam * (τ w).toReal)) from
        indicator_of_mem (s := {w | τ w < ⊤}) ht _]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsw : (s : ℝ≥0∞) < τ w := hw
      have hreal := ENNReal.toReal_mono ht.ne hsw.le
      rw [ENNReal.coe_toReal] at hreal
      exact mul_le_mul_of_nonpos_left hreal (neg_nonpos.2 hlam)
    · rw [show f w = 0 from indicator_of_notMem (s := {w | τ w < ⊤}) ht _]
      exact zero_le
  · rw [indicator_of_notMem hw, add_zero]
    by_cases ht : τ w < ⊤
    · rw [show f w = ENNReal.ofReal (Real.exp (-lam * (τ w).toReal)) from
        indicator_of_mem (s := {w | τ w < ⊤}) ht _]
      exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam) ENNReal.toReal_nonneg))
    · rw [show f w = 0 from indicator_of_notMem (s := {w | τ w < ⊤}) ht _]
      exact zero_le

/-- The uniform upper mean and the starting point's lower mean give a
one-step Laplace contraction for every strong Markov path family. The
contraction is fixed before the family and the cube. -/
theorem exit_one_cube_laplace (C c : NNReal) (hc : 0 < c) :
    ∃ q : ℝ≥0∞, q < 1 ∧
      ∀ (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)),
      IsStrongMarkovPathFamily L K →
      ∀ (U : Set (Vec d)), IsOpen U → ∀ T : NNReal, 0 < T →
      (∀ y ∈ U, (∫⁻ w, ContinuousPath.exitTime U w ∂(L y).toMeasure) ≤
        ((C * T : NNReal) : ℝ≥0∞)) →
      ∀ x : Vec d, ((c * T : NNReal) : ℝ≥0∞) ≤
        (∫⁻ w, ContinuousPath.exitTime U w ∂(L x).toMeasure) →
      ∫⁻ w, discountedStoppingWeight (T : ℝ)⁻¹ (ContinuousPath.exitTime U) w
          ∂(L x).toMeasure ≤ q := by
  let a := 1 - ENNReal.ofReal (Real.exp (-(c : ℝ) / 2))
  let p := ((c : ℝ≥0∞) / 2) / (C : ℝ≥0∞)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    refine ne_of_gt (tsub_pos_of_lt ?_)
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact Real.exp_lt_one_iff.2 (by linarith only [hc'])
  have hp : p ≠ 0 := by
    dsimp only [p]
    exact ENNReal.div_ne_zero.2 ⟨ENNReal.div_ne_zero.2
      ⟨ENNReal.coe_ne_zero.mpr hc.ne', by norm_num⟩, ENNReal.coe_ne_top⟩
  refine ⟨1 - a * p, ENNReal.sub_lt_self (by norm_num) (by norm_num) (mul_ne_zero ha hp), ?_⟩
  intro L K hStrong U hU T hT hmean x hlow
  let s : NNReal := c * T / 2
  let S : Set (ContinuousPath (Vec d)) := {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}
  let μ := (L x).toMeasure
  have h := exit_mean_le_cutoff_add_survival hStrong U hU x s (C * T) hmean
  have hs : ((c * T : NNReal) : ℝ≥0∞) = (s : ℝ≥0∞) + (s : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, show s + s = c * T by dsimp only [s]; ring]
  have hsurv : (s : ℝ≥0∞) ≤ ((C * T : NNReal) : ℝ≥0∞) * μ S :=
    (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 (hs ▸ hlow.trans h)
  have hprod : (T : ℝ≥0∞) * ((c : ℝ≥0∞) / 2) ≤ (T : ℝ≥0∞) * ((C : ℝ≥0∞) * μ S) := by
    rw [show (T : ℝ≥0∞) * ((c : ℝ≥0∞) / 2) = (s : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_mul, ENNReal.coe_ofNat, div_eq_mul_inv,
        div_eq_mul_inv]; ring]
    rw [← mul_assoc, mul_comm (T : ℝ≥0∞), ← ENNReal.coe_mul]
    exact hsurv
  have hpS : p ≤ μ S := ENNReal.div_le_of_le_mul'
    ((ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hT.ne') ENNReal.coe_ne_top).1 hprod)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hexp : -(T : ℝ)⁻¹ * (s : ℝ) = -(c : ℝ) / 2 := by
    push_cast [s]
    field_simp
  have hdisc := exit_discounted_add_survival_le_one (L := L) U hU x s (T : ℝ)⁻¹ (by positivity)
  dsimp only at hdisc
  rw [hexp] at hdisc
  change _ + a * μ S ≤ 1 at hdisc
  have hprodTop : a * p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (mul_le_mul_right hpS a) (lt_of_le_of_lt
      (mul_le_mul (tsub_le_self (a := (1 : ℝ≥0∞))) (prob_le_one (μ := μ)) zero_le zero_le)
      (by norm_num)))
  exact ENNReal.le_sub_of_add_le_right hprodTop ((add_le_add_right (mul_le_mul_right hpS a) _).trans hdisc)

end SpontaneousStochasticity.Goodexit
