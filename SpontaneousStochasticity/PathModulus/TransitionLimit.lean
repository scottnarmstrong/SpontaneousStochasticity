module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Passing compact-uniform transition tests through a weakly convergent law -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private theorem pathModulus_probability_tail {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    (h : Tendsto P atTop (𝓝 Q)) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set X, IsCompact K ∧ ∀ n, ((P n).toMeasure Kᶜ).toReal ≤ η := by
  let := upgradeIsCompletelyMetrizable X
  have hc := h.isCompact_insert_range.closure
  have ht := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨K, hK, fun n => ?_⟩
  have hP : (P n).toMeasure ∈
      {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ insert Q (range P)} :=
    ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩
  simpa only [ENNReal.toReal_ofReal hη.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail _ hP)

private theorem pathModulus_integral_norm_le_split {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {K : Set X}
    (hK : MeasurableSet K) {f : X → ℝ} (hf : Integrable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hnear : ∀ x ∈ K, ‖f x‖ ≤ a) (hfar : ∀ x ∈ Kᶜ, ‖f x‖ ≤ b) :
    ‖∫ x, f x ∂μ‖ ≤ a + b * (μ Kᶜ).toReal := by
  have hp (A : Set X) (hA : MeasurableSet A) (C : ℝ) (hC : ∀ x ∈ A, ‖f x‖ ≤ C) :
      ‖∫ x in A, f x ∂μ‖ ≤ C * (μ A).toReal := by
    have hh := norm_integral_le_of_norm_le_const ((ae_restrict_mem (μ := μ) hA).mono hC)
    rwa [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
  have hμ : (μ K).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num) (prob_le_one (μ := μ))
  rw [← integral_add_compl hK hf]
  have h1 := (hp K hK a hnear).trans ((mul_le_mul_of_nonneg_left hμ ha).trans_eq (mul_one a))
  exact (norm_add_le _ _).trans (add_le_add h1 (hp Kᶜ hK.compl b hfar))

/-- Uniform test convergence on compact sets suffices when the integrating
probability laws converge weakly and the tests are uniformly bounded. -/
theorem pathModulus_tendsto_integral_compact_uniform {d : ℕ}
    (P : ℕ → PathLaw d) (Q : PathLaw d) (hP : Tendsto P atTop (𝓝 Q))
    (W : ℕ → ContinuousPath (Vec d) →ᵇ ℝ) (U : ContinuousPath (Vec d) →ᵇ ℝ)
    (hU : ∀ K : Set (ContinuousPath (Vec d)), IsCompact K → TendstoUniformlyOn (fun n w => W n w) (fun w => U w) atTop K)
    (B : ℝ) (hB : 0 ≤ B) (hBnd : ∀ n w, ‖W n w - U w‖ ≤ B) :
    Tendsto (fun n => ∫ w, W n w ∂(P n).toMeasure) atTop (𝓝 (∫ w, U w ∂Q.toMeasure)) := by
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction U).continuousAt.tendsto.comp hP
  have hd : Tendsto (fun n => (∫ w, W n w ∂(P n).toMeasure) - ∫ w, U w ∂(P n).toMeasure)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2 * (B + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨K, hK, htail⟩ := pathModulus_probability_tail P Q hP hη
    have he := Metric.tendstoUniformlyOn_iff.mp (hU K hK) (ε / 2) (by linarith only [hε])
    filter_upwards [he] with n hn
    have hnear (w : ContinuousPath (Vec d)) (hw : w ∈ K) : ‖W n w - U w‖ ≤ ε / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact (hn w hw).le
    have hwi : Integrable (fun w => W n w) (P n).toMeasure :=
      Integrable.of_bound (W n).continuous.measurable.aestronglyMeasurable _ (ae_of_all _ (W n).norm_coe_le_norm)
    have hui : Integrable (fun w => U w) (P n).toMeasure :=
      Integrable.of_bound U.continuous.measurable.aestronglyMeasurable _ (ae_of_all _ U.norm_coe_le_norm)
    rw [dist_zero_right, ← integral_sub hwi hui]
    have hb := pathModulus_integral_norm_le_split (P n).toMeasure hK.isClosed.measurableSet
      (hwi.sub hui) (by linarith only [hε]) hnear (fun w _ => hBnd n w)
    have htail' : B * ((P n).toMeasure Kᶜ).toReal ≤ B * η :=
      mul_le_mul_of_nonneg_left (htail n) hB
    have hsmall : B * η < ε / 2 := by
      dsimp [η]
      have hden : 0 < 2 * (B + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      ring_nf
      linarith only [hε]
    exact hb.trans_lt (by linarith only [htail', hsmall])
  have h := hd.add ht
  rw [zero_add] at h
  exact h.congr (fun _ => sub_add_cancel _ _)

end SpontaneousStochasticity.PathModulus
