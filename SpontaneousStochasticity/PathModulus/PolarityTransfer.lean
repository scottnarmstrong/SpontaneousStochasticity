module

public import SpontaneousStochasticity.PathModulus.Hitting
public import SpontaneousStochasticity.PathModulus.Restart
public import SpontaneousStochasticity.PathModulus.OccupationTimes

/-! # From null occupation to null positive-time hitting windows -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- If the positive-hit starts of a fixed window have zero discounted occupation
under the starting law, the point is avoided at positive times in that window. -/
theorem measure_pointHit_positive_window_of_null_occupation {d : ℕ}
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (x y : Vec d) (T : ℝ≥0)
    (h : let Z := {z : Vec d | 0 < (L z).toMeasure (ContinuousPath.hitsSetBy T {y})}
      (∫⁻ w, (∫⁻ s in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w s.toNNReal))
        ∂(L x).toMeasure) = 0) :
    (L x).toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ T ∧ w t = y} = 0 := by
  let μ := (L x).toMeasure
  let E := ContinuousPath.hitsSetBy T {y}
  let Z := {z : Vec d | 0 < (L z).toMeasure E}
  have hE : MeasurableSet E := (pathHitsSetBy_isClosed T isClosed_singleton).measurableSet
  have hprob : Measurable (fun z => (L z).toMeasure E) :=
    (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hM.1)
  have hZ : MeasurableSet Z := measurableSet_lt measurable_const hprob
  have htimes (n : ℕ) := exists_measure_coordinate_eq_zero_of_discounted_occupation
    (L x) Z hZ h (b := 1 / ((n : ℝ) + 1)) (by positivity)
  choose s hs hsmall hsnull using htimes
  have hshift (n : ℕ) : μ (ContinuousPath.shift (s n) ⁻¹' E) = 0 := by
    have hr := pathModulus_measure_past_inter_shift hM x (s n) univ E MeasurableSet.univ hE
    rw [univ_inter, Measure.restrict_univ] at hr
    rw [hr]
    have hi : Measurable (fun w : ContinuousPath (Vec d) => (L (w (s n))).toMeasure E) :=
      hprob.comp (ContinuousPath.continuous_eval (s n)).measurable
    apply (lintegral_eq_zero_iff hi).mpr
    filter_upwards [compl_mem_ae_iff.mpr (hsnull n)] with w hw
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (show ¬ 0 < (L (w (s n))).toMeasure E from hw))
  have hsub : {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ t ≤ T ∧ w t = y} ⊆
      ⋃ n : ℕ, ContinuousPath.shift (s n) ⁻¹' E := by
    rintro w ⟨t, ht, htT, hwy⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr ht)
    have hst : s n ≤ t := NNReal.coe_le_coe.mp ((hsmall n).trans hn.le)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨⟨t - s n, tsub_le_self.trans htT⟩, ?_⟩
    change ContinuousPath.shift (s n) w (t - s n) = y
    rw [ContinuousPath.shift_apply, add_comm, tsub_add_cancel_of_le hst, hwy]
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr hshift)

/-- A time marginal atom is bounded by the probability of hitting its value at a positive time. -/
theorem measure_timeAtom_le_positiveHit {d : ℕ} (Q : PathLaw d) (y : Vec d) {T : ℝ≥0} (hT : 0 < T) :
    Q.toMeasure {w : ContinuousPath (Vec d) | w T = y} ≤
      Q.toMeasure {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} :=
  measure_mono fun _ hw => ⟨T, hT, hw⟩

/-- The probability of a prescribed finite path is bounded by that of its endpoint. -/
theorem measure_pathAtom_le_timeAtom {d : ℕ} (Q : PathLaw d) (T : ℝ≥0)
    (v : C(Icc (0 : ℝ≥0) T, Vec d)) :
    Q.toMeasure {w : ContinuousPath (Vec d) | ∀ t : Icc (0 : ℝ≥0) T, w t.1 = v t} ≤
      Q.toMeasure {w : ContinuousPath (Vec d) | w T = v ⟨T, zero_le, le_rfl⟩} :=
  measure_mono fun _ hw => hw ⟨T, zero_le, le_rfl⟩

end SpontaneousStochasticity.PathModulus
