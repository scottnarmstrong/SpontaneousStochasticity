module

public import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Extending the invariant compact tests to open balls -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private noncomputable def ballTest {d : ℕ} (y : Vec d) (r : ℝ) (n : ℕ) : Vec d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min 1 (((n : ℝ) + 1) * max 0 (r - dist z y)))
    (continuous_const.min (continuous_const.mul
      (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))))
    1 (fun z => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _)

private theorem ballTest_nonneg {d : ℕ} (y : Vec d) (r : ℝ) (n : ℕ) (z : Vec d) :
    0 ≤ ballTest y r n z :=
  le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _))

private theorem ballTest_compact {d : ℕ} (y : Vec d) (r : ℝ) (n : ℕ) :
    HasCompactSupport (ballTest y r n) := by
  apply (isCompact_closedBall y r).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hn
  have hr : r - dist z y ≤ 0 := sub_nonpos.mpr (le_of_not_ge hn)
  have heq : ballTest y r n z = 0 := by
    change min 1 (((n : ℝ) + 1) * max 0 (r - dist z y)) = 0
    rw [max_eq_left hr, mul_zero, min_eq_right zero_le_one]
  exact hz heq

private theorem iSup_ballTest {d : ℕ} (y : Vec d) (r : ℝ) (z : Vec d) :
    (⨆ n, ENNReal.ofReal (ballTest y r n z)) = (Metric.ball y r).indicator 1 z := by
  by_cases hz : z ∈ Metric.ball y r
  · rw [indicator_of_mem hz, Pi.one_apply]
    apply le_antisymm (iSup_le fun n => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hr : 0 < r - dist z y := sub_pos.mpr hz
    obtain ⟨n, hn⟩ := exists_nat_ge ((r - dist z y)⁻¹)
    have hmul := (inv_le_iff_one_le_mul₀ hr).mp hn
    have hh : 1 ≤ ((n : ℝ) + 1) * max 0 (r - dist z y) := by
      rw [max_eq_right hr.le]
      calc
        _ ≤ (n : ℝ) * (r - dist z y) := by simpa only [mul_comm] using hmul
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have heq : ballTest y r n z = 1 := min_eq_left hh
    rw [← ENNReal.ofReal_one, ← heq]
    exact le_iSup (fun n => ENNReal.ofReal (ballTest y r n z)) n
  · rw [indicator_of_notMem hz]
    have hr : r - dist z y ≤ 0 := sub_nonpos.mpr (le_of_not_gt hz)
    have heq (n : ℕ) : ballTest y r n z = 0 := by
      change min 1 (((n : ℝ) + 1) * max 0 (r - dist z y)) = 0
      rw [max_eq_left hr, mul_zero, min_eq_right zero_le_one]
    simp only [heq, ENNReal.ofReal_zero, iSup_const]

/-- Compact-test Lebesgue invariance extends to the probability of membership
in each open ball, by increasing continuous approximations. -/
theorem pathModulus_lintegral_ball_of_selected_invariance {d : ℕ}
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) {L' : Vec d → PathLaw d}
    (hdual : Interfaces.Markov.selectedLebesgueDuality L L')
    (y : Vec d) (r : ℝ) (t : ℝ≥0) :
    (∫⁻ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w t ∈ Metric.ball y r}) =
      volume (Metric.ball y r) := by
  let Q : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x => (L x).toMeasure, measurable_subtype_coe.comp hM.1⟩
  let f (n : ℕ) (z : Vec d) := ENNReal.ofReal (ballTest y r n z)
  have hf (n : ℕ) : Measurable (f n) := (ballTest y r n).continuous.measurable.ennreal_ofReal
  have hm : Monotone f := by
    intro n m hnm z
    apply ENNReal.ofReal_le_ofReal
    change min 1 (((n : ℝ) + 1) * max 0 (r - dist z y)) ≤
      min 1 (((m : ℝ) + 1) * max 0 (r - dist z y))
    gcongr
  let g (n : ℕ) (x : Vec d) := ∫⁻ w, f n (w t) ∂Q x
  have hg (n : ℕ) : Measurable (g n) :=
    ((hf n).comp (ContinuousPath.continuous_eval t).measurable).lintegral_kernel
  have hgmono : Monotone g := fun _ _ h x => lintegral_mono fun w => hm h (w t)
  have hC (n : ℕ) : (∫⁻ x, g n x) = ∫⁻ x, f n x := by
    let B := ballTest y r n
    obtain ⟨hI, _, hEq⟩ := hdual t B B (ballTest_compact y r n) (ballTest_compact y r n)
    have hInt (x : Vec d) : Integrable (fun w : ContinuousPath (Vec d) => B (w t)) (L x).toMeasure :=
      Integrable.of_bound (B.continuous.measurable.comp
        (ContinuousPath.continuous_eval t).measurable).aestronglyMeasurable ‖B‖
        (ae_of_all _ fun w => B.norm_coe_le_norm (w t))
    have hE (x : Vec d) : g n x = ENNReal.ofReal (∫ w, B (w t) ∂(L x).toMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt x) (ae_of_all _ fun w =>
        ballTest_nonneg y r n (w t))).symm
    rw [lintegral_congr hE, ← ofReal_integral_eq_lintegral_ofReal hI,
      hEq, ofReal_integral_eq_lintegral_ofReal]
    · exact B.continuous.integrable_of_hasCompactSupport (ballTest_compact y r n)
    · exact ae_of_all _ (ballTest_nonneg y r n)
    · exact ae_of_all _ fun x => integral_nonneg fun w => ballTest_nonneg y r n (w t)
  have hlt : ∀ x, (⨆ n, g n x) =
      (L x).toMeasure {w : ContinuousPath (Vec d) | w t ∈ Metric.ball y r} := by
    intro x
    change (⨆ n, ∫⁻ w : ContinuousPath (Vec d), f n (w t) ∂Q x) = _
    rw [← lintegral_iSup (f := fun n (w : ContinuousPath (Vec d)) => f n (w t))
      (fun n => (hf n).comp (ContinuousPath.continuous_eval t).measurable)
      (fun _ _ h w => hm h (w t))]
    simp_rw [show ∀ z, (⨆ n, f n z) = (Metric.ball y r).indicator 1 z from iSup_ballTest y r]
    have hpre : MeasurableSet {w : ContinuousPath (Vec d) | w t ∈ Metric.ball y r} :=
      (ContinuousPath.continuous_eval t).measurable Metric.isOpen_ball.measurableSet
    rw [← lintegral_indicator_one hpre]
    apply lintegral_congr
    intro w
    by_cases hw : w t ∈ Metric.ball y r
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ {w : ContinuousPath (Vec d) |
        w t ∈ Metric.ball y r} from hw)]
      rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ {w : ContinuousPath (Vec d) |
        w t ∈ Metric.ball y r} from hw)]
  calc
    _ = ∫⁻ x, ⨆ n, g n x := lintegral_congr fun x => (hlt x).symm
    _ = ⨆ n, ∫⁻ x, g n x := lintegral_iSup hg hgmono
    _ = ⨆ n, ∫⁻ x, f n x := congrArg iSup (funext hC)
    _ = ∫⁻ x, ⨆ n, f n x := (lintegral_iSup hf hm).symm
    _ = _ := (lintegral_congr (iSup_ballTest y r)).trans
      (lintegral_indicator_one Metric.isOpen_ball.measurableSet)

end SpontaneousStochasticity.PathModulus
