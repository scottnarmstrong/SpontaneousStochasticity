module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Deductions.Dynkin.Discount
import SpontaneousStochasticity.Deductions.Dynkin.Summation

/-! # The discounted Dynkin formula for smooth diffusions -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

/-- Proposition 7.8, Step 1. The deterministic-time discounted generator
identity for every Markov family solving the additive-noise equation. -/
theorem dynkin : dynkinStmt := by
  intro d _ h ν L hL hDiff a ha f x t
  obtain ⟨X, H⟩ := solution_exists hDiff
  let g := discountedGenerator h ν a f
  let F (s : ℝ) := Real.exp (-a * s) * expect L f x s.toNNReal
  let G (s : ℝ) := Real.exp (-a * s) * expect L g x s.toNNReal
  obtain ⟨B, hB⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨M, hM⟩ := discount_bounded h ν a f
  have hg := discount_continuous h ν a f
  have hG : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (expect_continuous L hg hM x)
  have hstep : ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, ∀ q > 0, q < δ →
      ‖F (s + q) - F s - q * G s‖ ≤ ε * q := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (discounted_increment H hL f ha.le hε x))
    refine ⟨δ, hδ, fun s hs q hq hqδ => ?_⟩
    have hdist : dist q.toNNReal (0 : ℝ≥0) < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, Real.coe_toNNReal _ hq.le, sub_zero, abs_of_nonneg hq.le]
      exact hqδ
    have hq' : q.toNNReal ∈ Ioi (0 : ℝ≥0) := Real.toNNReal_pos.mpr hq
    have he := hball hdist hq' s.toNNReal
    change ‖Real.exp (-a * (s + q)) * expect L f x (s + q).toNNReal -
      Real.exp (-a * s) * expect L f x s.toNNReal -
      q * (Real.exp (-a * s) * expect L g x s.toNNReal)‖ ≤ ε * q
    rw [Real.toNNReal_add hs hq.le]
    rw [NNReal.coe_add, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hq.le] at he
    exact he
  have hsum := sum_uniform_increments (show (0 : ℝ) ≤ t from t.2) hG hstep
  have hF0 : F 0 = f x := by simp [F, expect_zero hL]
  rw [hF0, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)] at hsum
  have hSource : ∀ y, discountedSource h ν a f y = -g y := by
    intro y
    change discountedSource h ν a f y = -(discountedGenerator h ν a f y)
    rw [generator_source, discountedGenerator]
    ring
  let μ := (L x).toMeasure
  let A (w : ContinuousPath (Vec d)) := Real.exp (-a * (t : ℝ)) * f (w t)
  let O (w : ContinuousPath (Vec d)) :=
    ∫ s in Ioc (0 : ℝ) (t : ℝ), Real.exp (-a * s) * g (w s.toNNReal)
  have hInt := expect_discount_integral L (f := g) hg hM ha.le x t
  have hIf : Integrable A μ :=
    (expect_integrable L f.contDiff.continuous.measurable hB x t).const_mul
      (Real.exp (-a * (t : ℝ)))
  have hIo : Integrable O μ := hInt.1
  have hA : (∫ w, A w ∂μ) = F (t : ℝ) := calc
    _ = Real.exp (-a * (t : ℝ)) * expect L f x t := integral_const_mul _ _
    _ = _ := by simp [F]
  have hO : (∫ w, O w ∂μ) = ∫ s in Ioc (0 : ℝ) (t : ℝ), G s := hInt.2
  have hPay : (∫ w, A w + -O w ∂μ) = F (t : ℝ) - ∫ s in Ioc (0 : ℝ) (t : ℝ), G s := calc
    _ = (∫ w, A w ∂μ) + (∫ w, -O w ∂μ) := by
      simpa only [Pi.neg_apply] using (integral_add hIf hIo.neg)
    _ = (∫ w, A w ∂μ) - (∫ w, O w ∂μ) := by rw [integral_neg, sub_eq_add_neg]
    _ = _ := congrArg₂ (· - ·) hA hO
  simp_rw [hSource, mul_neg, integral_neg]
  change f x = ∫ w, A w + -O w ∂μ
  have hfinal : f x = F (t : ℝ) - ∫ s in Ioc (0 : ℝ) (t : ℝ), G s := by linarith only [hsum]
  exact hfinal.trans hPay.symm

end

end SpontaneousStochasticity.Deductions.Dynkin
