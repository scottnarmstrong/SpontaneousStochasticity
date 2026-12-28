module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.PathResults.StoppedLimit.Process
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Indicator

/-! # Weak convergence of integrals on continuity events -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

private theorem map_tendsto_of_ae_continuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μn : ι → PathLaw d} {μ : PathLaw d}
    (hμ : Tendsto μn l (𝓝 μ)) {F : ContinuousPath (Vec d) → ℝ}
    (hF : Measurable F) (hcont : ∀ᵐ w ∂μ.toMeasure, ContinuousAt F w) :
    Tendsto (fun n => (μn n).map F) l (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hG.measurableSet]
  have hEq : μ.toMeasure (F ⁻¹' G) = μ.toMeasure (interior (F ⁻¹' G)) := by
    apply measure_congr
    filter_upwards [hcont] with w hw
    exact propext ⟨fun h => mem_interior_iff_mem_nhds.mpr (hw.preimage_mem_nhds (hG.mem_nhds h)),
      fun h => interior_subset h⟩
  rw [hEq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans ?_
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => by
    rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hG.measurableSet]
    exact measure_mono interior_subset

private theorem integral_tendsto_of_ae_continuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μn : ι → PathLaw d} {μ : PathLaw d}
    (hμ : Tendsto μn l (𝓝 μ)) {F : ContinuousPath (Vec d) → ℝ}
    (hF : Measurable F) (hcont : ∀ᵐ w ∂μ.toMeasure, ContinuousAt F w)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ w, ‖F w‖ ≤ C) :
    Tendsto (fun n => ∫ w, F w ∂(μn n).toMeasure) l (𝓝 (∫ w, F w ∂μ.toMeasure)) := by
  let clip : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun a => max (-C) (min C a), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * C) (fun a b => by
      rw [Real.dist_eq, abs_le]
      have upper (x : ℝ) : max (-C) (min C x) ≤ C :=
        max_le (by linarith only [hC]) (min_le_left _ _)
      have lower (x : ℝ) : -C ≤ max (-C) (min C x) := le_max_left _ _
      change -(2 * C) ≤ max (-C) (min C a) - max (-C) (min C b) ∧
        max (-C) (min C a) - max (-C) (min C b) ≤ 2 * C
      exact ⟨by linarith only [lower a, upper b], by linarith only [upper a, lower b]⟩)
  have heq (w : ContinuousPath (Vec d)) : clip (F w) = F w := by
    have hw := abs_le.mp (show |F w| ≤ C from hbound w)
    change max (-C) (min C (F w)) = F w
    rw [min_eq_right hw.2, max_eq_right hw.1]
  have hintegral (ν : PathLaw d) :
      (∫ a, clip a ∂(ν.map F).toMeasure) = ∫ w, F w ∂ν.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hF.aemeasurable clip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall heq)
  simpa only [hintegral] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (map_tendsto_of_ae_continuousAt hμ hF hcont)) clip

private theorem indicator_continuousAt {A : Set Path} {F : Path → ℝ} {w : Path}
    (hA : w ∉ frontier A) (hf : ContinuousAt F w) : ContinuousAt (A.indicator F) w := by
  have hc : ContinuousAt (A.indicator fun _ => (1 : ℝ)) w :=
    continuousOn_const.continuousAt_indicator hA
  convert hc.mul hf using 1
  ext p
  by_cases hp : p ∈ A <;> simp [hp]

variable {Q : Opens (Vec d)} {a : ℝ} {u f : C(Vec d, ℝ)}
  {ν : ℕ → PathLaw d} {μ : PathLaw d}

/-- At a continuity side, expectations on continuity events converge
even when the potential varies uniformly along the sequence of laws. -/
theorem tendsto_test_integral (hν : Tendsto ν atTop (𝓝 μ))
    (he : ∀ᵐ w ∂μ.toMeasure, ContinuousAt (ContinuousPath.exitTime (Q : Set (Vec d))) w)
    (ha : 0 < a) {b c : ℝ} (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    {v : ℕ → C(Vec d, ℝ)} (hv : ∀ n y, ‖v n y‖ ≤ b)
    (hvlim : TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop)
    {A : Set Path} (hA : MeasurableSet A) (hnull : μ.toMeasure (frontier A) = 0)
    (t : ℝ≥0) :
    Tendsto (fun n => ∫ w in A, stoppedPotentialProcess Q a (v n) f t w ∂(ν n).toMeasure)
      atTop (𝓝 (∫ w in A, stoppedPotentialProcess Q a u f t w ∂μ.toMeasure)) := by
  let F := stoppedPotentialProcess Q a u f t
  let G (n : ℕ) := stoppedPotentialProcess Q a (v n) f t
  have hm : Measurable F := process_measurable _ _ _ _ _
  have hcont : ∀ᵐ w ∂μ.toMeasure, ContinuousAt (A.indicator F) w := by
    have hfr : ∀ᵐ w ∂μ.toMeasure, w ∉ frontier A := ae_iff.mpr (by simpa using hnull)
    filter_upwards [he, hfr] with w hw hw'
    apply indicator_continuousAt hw'
    exact process_tendsto (R := fun _ => Q) (p := id) tendsto_id tendsto_const_nhds hw
  have hb := (norm_nonneg _).trans (hu 0)
  have hc := (norm_nonneg _).trans (hf 0)
  have hlim := integral_tendsto_of_ae_continuousAt hν (hm.indicator hA) hcont
    (C := b + c * t) (by positivity)
    (fun w => (norm_indicator_le_norm_self F w).trans (process_bound Q ha hu hf t w))
  simp only [integral_indicator hA] at hlim
  have herr : Tendsto (fun n => (∫ w in A, F w ∂(ν n).toMeasure) -
      ∫ w in A, G n w ∂(ν n).toMeasure) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hvlim (ε / 2) (half_pos hε)] with n hn
    have h1 : Integrable F (ν n).toMeasure := process_integrable Q ha hu hf t _
    have h2 : Integrable (G n) (ν n).toMeasure := process_integrable Q ha (hv n) hf t _
    rw [dist_zero_right, ← integral_sub h1.integrableOn h2.integrableOn]
    have hbound (w : Path) : ‖F w - G n w‖ ≤ ε / 2 :=
      process_sub_bound Q ha f (fun y => by rw [← dist_eq_norm]; exact (hn y).le) t w
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right (half_pos hε).le
      (by rw [measureReal_restrict_apply_univ]; exact measureReal_le_one)) (half_lt_self hε)
  simpa only [sub_sub_cancel, sub_zero, F, G] using hlim.sub herr

end

end SpontaneousStochasticity.PathResults.StoppedLimit
