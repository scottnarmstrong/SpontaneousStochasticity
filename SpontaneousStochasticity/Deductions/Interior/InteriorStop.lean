module

public import SpontaneousStochasticity.Deductions.Interior.Stopping
import SpontaneousStochasticity.Deductions.Interior.Smooth
import SpontaneousStochasticity.Deductions.Interior.Commutator
import SpontaneousStochasticity.Brown.StoppingGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The weak resolvent identity up to a bounded inner exit -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown Filter Homogenization MarkovProcess MeasureTheory Metric PathResults ProbabilityTheory Set
open scoped ENNReal NNReal Topology

variable {d : ℕ} {a : ℝ} {u f : Vec d → ℝ}

theorem start_ae {L : Family d} (hL : markovFamily L) (x : Vec d) :
    ∀ᵐ w ∂(L x).toMeasure, w 0 = x :=
  (mem_ae_iff_prob_eq_one
    ((ContinuousPath.continuous_eval 0).measurable (measurableSet_singleton x))).mpr (hL.2.1 x)

private theorem time_integral_tendsto {V : Set (Vec d)} (hV : IsOpen V)
    (w : ContinuousPath (Vec d)) (hw : w 0 ∈ V) (t : ℝ≥0) (ha : 0 ≤ a)
    {G : ℕ → Vec d → ℝ} {M : ℝ} (hG : ∀ n, Measurable (G n))
    (hM : ∀ n x, ‖G n x‖ ≤ M)
    (hlim : ∀ x ∈ closure V, Tendsto (fun n => G n x) atTop (𝓝 (f x))) :
    let S := ContinuousPath.exitTimeTrunc V t w
    Tendsto (fun n => ∫ s in (0 : ℝ)..(S : ℝ),
      Real.exp (-a * s) * G n (w s.toNNReal)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(S : ℝ), Real.exp (-a * s) * f (w s.toNNReal))) := by
  intro S
  simp_rw [intervalIntegral.integral_of_le S.coe_nonneg]
  have hev : Measurable (fun s : ℝ => w s.toNNReal) :=
    w.continuous.measurable.comp measurable_real_toNNReal
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro n
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      ((hG n).comp hev)).aestronglyMeasurable
  · exact integrableOn_const (measure_Ioc_lt_top.ne)
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := (S : ℝ)))] with s hs
    rw [norm_mul]
    exact (mul_le_mul (brownian_exp_discount_norm_le_one ha hs.1.le) (hM _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := (S : ℝ)))] with s hs
    have hsS : s.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact (hlim _ (brownian_mem_closure_of_le_exitTimeTrunc V hV w hw t _ hsS)).const_mul _

/-- Proposition 7.8. The weak solution satisfies the stopped discounted
identity on any inner open set with a positive margin from the boundary. -/
theorem weak_stop_interior (dyn : dynkinStmt) (hd : 2 ≤ d) {h : Yaglom.SmoothStream d}
    {ν : Ioi (0 : ℝ)} {L : Family d} (hL : markovFamily L) (hX : IsDiffusion h ν L)
    {Q V : Set (Vec d)} (hQ : IsOpen Q) (hQc : IsCompact (closure Q)) (hV : IsOpen V)
    (δ : Ioi (0 : ℝ)) (hmargin : ∀ y ∈ closure V, closedBall y δ.1 ⊆ Q)
    (ha : 0 < a) (hu : represents Q ν a h.1 f u) (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : V) (t : ℝ≥0) :
    u x = ∫ w, payoff a u f (ContinuousPath.exitTimeTrunc V t w) w ∂(L x).toMeasure := by
  let μ := (L x).toMeasure
  let S := ContinuousPath.exitTimeTrunc V t
  let W n := brownianMollify δ n u
  let F n := brownianMollify δ n f
  let G n := (closure V).indicator (discountedSource h ν a (W n))
  have huc : HasCompactSupport u :=
    hQc.of_isClosed_subset isClosed_closure (closure_mono fun y hy =>
      by_contra fun hn => hy (hu.2.1 y hn))
  have hW (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (W n) :=
    brownianMollify_contDiff δ n hu.1.locallyIntegrable
  have hWc (n : ℕ) : HasCompactSupport (W n) := brownianMollify_hasCompactSupport δ n huc
  have hG (n : ℕ) : Measurable (G n) :=
    (source_continuous h ν a (hW n)).measurable.indicator isClosed_closure.measurableSet
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.1
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨⟨E, hE0, hE⟩, hlim⟩ := commutator_control h hu.1 huc δ
  have hWu (y : Vec d) : Tendsto (fun n => W n y) atTop (𝓝 (u y)) :=
    brownianMollify_tendsto δ hu.1.measurable.aestronglyMeasurable hu.1.continuousAt
  have hG_eq (n : ℕ) (y : Vec d) (hy : y ∈ closure V) :
      G n y = F n y + commutator (kernel δ n) h u y := by
    exact (indicator_of_mem hy _).trans (mollified_equation hQ h hu hf δ n y (hmargin y hy))
  have hGf (y : Vec d) (hy : y ∈ closure V) :
      Tendsto (fun n => G n y) atTop (𝓝 (f y)) := by
    have he : Tendsto (fun n => commutator (kernel δ n) h u y) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (hlim ε hε).mono fun n hn => by simpa only [dist_zero_right] using hn y
    have hF : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
      brownianMollify_tendsto δ hf.measurable.aestronglyMeasurable hf.continuousAt
    simpa only [add_zero, hG_eq _ y hy] using hF.add he
  have hGb (n : ℕ) (y : Vec d) : ‖G n y‖ ≤ B + E := by
    by_cases hy : y ∈ closure V
    · rw [hG_eq n y hy]
      exact (norm_add_le _ _).trans (add_le_add (brownianMollify_norm_le δ n hB y) (hE n y))
    · rw [show G n y = 0 from indicator_of_notMem hy _, norm_zero]
      exact add_nonneg ((norm_nonneg _).trans (hB 0)) hE0
  have hstart : ∀ᵐ w ∂μ, w 0 ∈ V := (start_ae hL x).mono fun w hw => hw ▸ x.2
  have hId (n : ℕ) : W n x = ∫ w, payoff a (W n) (G n) (S w) w ∂μ := by
    refine (smooth_stop dyn hd hL hX ha (hW n) (hWc n) hV x t).trans (integral_congr_ae ?_)
    filter_upwards [hstart] with w hw
    unfold payoff
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (S w).coe_nonneg] at hs
    have hy := brownian_mem_closure_of_le_exitTimeTrunc V hV w hw t _
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    exact congrArg (Real.exp (-a * s) * ·) (indicator_of_mem hy _).symm
  have hT : Tendsto (fun n => ∫ w, payoff a (W n) (G n) (S w) w ∂μ) atTop
      (𝓝 (∫ w, payoff a u f (S w) w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A + (t : ℝ) * (B + E))
    · exact fun n => (payoff_at_stop_measurable (a := a) (hW n).continuous.measurable
        (hG n) hV t).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun w => payoff_bound ha.le
        (brownianMollify_norm_le δ n hA) (hGb n) (ContinuousPath.exitTimeTrunc_le V t w) w
    · filter_upwards [hstart] with w hw
      exact ((hWu (w (S w))).const_mul _).add
        (time_integral_tendsto hV w hw t ha.le hG hGb hGf)
  exact tendsto_nhds_unique (hWu x) (hT.congr fun n => (hId n).symm)

end SpontaneousStochasticity.Deductions.Interior
