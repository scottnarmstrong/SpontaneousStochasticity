module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Markov.UniformDecay
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Decay of the limiting transition operators at distant starting points -/

public section

namespace SpontaneousStochasticity.PathResults.Selection

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

variable {d : ℕ} {V : ℕ → Family d} {L : Family d}

private theorem norm_continuous : Continuous (euclideanNorm : Vec d → ℝ) :=
  Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_euclideanNorm

private theorem arrival_open (R : ℝ) (T : ℝ≥0) : IsOpen (arrival (d := d) R T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨s, hs, hw⟩
  have hc : Continuous (fun u : ContinuousPath (Vec d) => euclideanNorm (u s)) :=
    norm_continuous.comp (ContinuousPath.continuous_eval s)
  filter_upwards [(hc.tendsto w).eventually (eventually_lt_nhds hw)] with u hu
  exact ⟨s, hs, hu⟩

private theorem arrival_decay (hlim : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (hfar : farField V) {R : ℝ} (hR : 0 < R) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun x => ((L x).toMeasure (arrival R T)).toReal) (cocompact (Vec d)) (𝓝 0) := by
  have h : Tendsto (fun x => (L x).toMeasure (arrival R T)) (cocompact (Vec d)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfar R hR T hT)
      (fun _ => zero_le) fun x => ?_
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hlim x)
      (arrival_open R T)).trans liminf_le_limsup
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at ht
  exact ht

private theorem bound_by_arrival (μ : PathLaw d) (f : C₀(Vec d, ℝ))
    {a R : ℝ} (ha : 0 ≤ a) (hf : ∀ y, R ≤ euclideanNorm y → ‖f y‖ ≤ a)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ‖∫ w, f (w t) ∂μ.toMeasure‖ ≤ a + (μ.toMeasure (arrival R T)).toReal * ‖f.toBCF‖ := by
  let A := arrival (d := d) R T
  have hA : MeasurableSet A := (arrival_open R T).measurableSet
  have hi : Integrable (A.indicator (fun _ => ‖f.toBCF‖)) μ.toMeasure :=
    (integrable_const _).indicator hA
  refine (norm_integral_le_of_norm_le ((integrable_const a).add hi)
    (ae_of_all _ fun w => ?_)).trans ?_
  · change ‖f (w t)‖ ≤ a + A.indicator (fun _ => ‖f.toBCF‖) w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact (f.toBCF.norm_coe_le_norm _).trans (le_add_of_nonneg_left ha)
    · rw [indicator_of_notMem hw, add_zero]
      exact hf _ (le_of_not_gt fun h => hw ⟨t, ht, h⟩)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const a) hi, integral_indicator hA, setIntegral_const,
      integral_const, probReal_univ, one_smul, smul_eq_mul, measureReal_def]

/-- Lemma 7.5, Step 7. The iterated arrival bound implies the Feller
property of the semigroup with the prescribed limiting marginals. -/
theorem feller (hlim : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (hc : Continuous L) {K : SubMarkovKernelSemigroup (Vec d)}
    (hK : IsStrongMarkovPathFamily L K) (hfar : farField V) : K.IsFellerKernelSemigroup := by
  apply Markov.selected_feller_of_uniform_decay L hc K hK.2.2.2.1
  intro f T ε hε
  have ha := half_pos hε
  obtain ⟨B, hB, hsmall⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty f) _ ha)
  obtain ⟨r, hr⟩ := hB.bddAbove_image norm_continuous.continuousOn
  let R := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hf (y : Vec d) (hy : R ≤ euclideanNorm y) : ‖f y‖ ≤ ε / 2 := by
    have hyB : y ∉ B := fun h =>
      (lt_add_one (max r 0)).not_ge (hy.trans ((hr (mem_image_of_mem euclideanNorm h)).trans
        (le_max_left r 0)))
    have hfy : dist (f y) 0 < ε / 2 := hsmall hyB
    rw [dist_zero_right] at hfy
    exact hfy.le
  have hT : T < T + 1 := lt_add_of_pos_right _ zero_lt_one
  have htail := (arrival_decay hlim hfar hR (zero_le.trans_lt hT)).mul_const ‖f.toBCF‖
  rw [zero_mul] at htail
  filter_upwards [htail.eventually (eventually_lt_nhds ha)] with x hx t ht
  refine (bound_by_arrival (L x) f ha.le hf (ht.trans hT.le)).trans_lt ?_
  exact (add_lt_add_right hx (ε / 2)).trans_eq (add_halves ε)

end SpontaneousStochasticity.PathResults.Selection
