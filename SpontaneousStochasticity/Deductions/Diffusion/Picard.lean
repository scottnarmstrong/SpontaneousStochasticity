module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Pathwise Picard iteration for the smooth equation of Proposition 7.8

On each time interval the factorial estimate is uniform over the driving path.
The constants can depend on the stream.
-/

public section

namespace SpontaneousStochasticity.Deductions.Diffusion

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- The column drift is bounded and globally Lipschitz. -/
theorem drift_bounds (h : SmoothStream d) :
    (∃ M : ℝ, ∀ x, ‖drift h x‖ ≤ M) ∧ ∃ K : ℝ≥0, LipschitzWith K (drift h) := by
  obtain ⟨hc, hs, _⟩ := streamVelocity_smooth_compact_divergence_free h
  exact ⟨hs.exists_bound_of_continuous hc.continuous,
    hc.lipschitzWith_of_hasCompactSupport hs (by simp)⟩

theorem drift_continuous (h : SmoothStream d) : Continuous (drift h) :=
  (drift_bounds h).2.choose_spec.continuous

theorem integrand_continuous (h : SmoothStream d) (p : ContinuousPath (Vec d)) :
    Continuous (fun s : ℝ => drift h (p s.toNNReal)) :=
  (drift_continuous h).comp (p.continuous.comp continuous_real_toNNReal)

theorem primitive {f : ℝ → Vec d} (hf : ∀ a b, IntervalIntegrable f volume a b) :
    Continuous (fun t : ℝ≥0 => ∫ s in Ioc (0 : ℝ) t.val, f s) := by
  have he : (fun t : ℝ≥0 => ∫ s in Ioc (0 : ℝ) t.val, f s) =
      (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t.val, f s) :=
    funext fun t => (intervalIntegral.integral_of_le t.2).symm
  rw [he]
  exact (intervalIntegral.continuous_primitive hf 0).comp NNReal.continuous_coe

/-- One step of the integral equation with driving path w. -/
@[expose] def step (h : SmoothStream d) (w p : ContinuousPath (Vec d)) :
    ContinuousPath (Vec d) where
  toFun t := w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (p s.toNNReal)
  continuous_toFun := w.continuous.add
    (primitive fun _ _ => (integrand_continuous h p).intervalIntegrable _ _)

/-- Start the iteration at the unperturbed path. -/
@[expose] def picard (h : SmoothStream d) (w : ContinuousPath (Vec d)) (n : ℕ) :=
  (step h w)^[n] w

private theorem integral_factor (K C : ℝ) (t : ℝ≥0) (n : ℕ) :
    (∫ s in Ioc (0 : ℝ) t.val, K * (C * ((K * s)^n / n.factorial))) =
      C * ((K * t.val)^(n+1) / (n+1).factorial) := by
  rw [← intervalIntegral.integral_of_le t.2]
  simp_rw [mul_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), Nat.factorial_succ]
  push_cast
  rw [mul_inv_rev]
  ring

/-- Two seeds lose their influence at factorial rate. -/
private theorem iterate_estimate {h : SmoothStream d} {K : ℝ≥0} (hK : LipschitzWith K (drift h))
    (w p q : ContinuousPath (Vec d)) (T : ℝ≥0) {C : ℝ}
    (hC : ∀ t ≤ T, ‖p t - q t‖ ≤ C) (n : ℕ) :
    ∀ t ≤ T, ‖(step h w)^[n] p t - (step h w)^[n] q t‖ ≤
      C * (((K : ℝ) * t.val)^n / n.factorial) := by
  induction n with
  | zero => simpa using hC
  | succ n ih =>
    intro t ht
    let u := (step h w)^[n] p
    let v := (step h w)^[n] q
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← integral_factor (K : ℝ) C t n]
    change ‖(w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (u s.toNNReal)) -
      (w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (v s.toNNReal))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← integral_sub (integrand_continuous h u).integrableOn_Ioc
      (integrand_continuous h v).integrableOn_Ioc]
    refine norm_integral_le_of_norm_le (Continuous.integrableOn_Ioc (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hst : s.toNNReal ≤ t := (Real.toNNReal_le_toNNReal hs.2).trans_eq
      Real.toNNReal_coe
    refine (hK.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    have hb := ih s.toNNReal (hst.trans ht)
    rw [show s.toNNReal.val = s from Real.coe_toNNReal s hs.1.le] at hb
    exact hb

private theorem step_bound {h : SmoothStream d} {M : ℝ} (hM : ∀ x, ‖drift h x‖ ≤ M)
    (w p : ContinuousPath (Vec d)) (t : ℝ≥0) :
    ‖w t - step h w p t‖ ≤ M * t.val := by
  change ‖w t - (w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (p s.toNNReal))‖ ≤ _
  rw [sub_add_cancel_left, norm_neg]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) (fun _ _ => hM _)).trans ?_
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left t.2]

private theorem picard_cauchy (h : SmoothStream d) (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    CauchySeq (fun n => picard h w n t) := by
  obtain ⟨⟨M, hM⟩, K, hK⟩ := drift_bounds h
  have hM0 := (norm_nonneg _).trans (hM 0)
  refine cauchySeq_of_le_tendsto_0' (fun n => M * t.val *
    (((K : ℝ) * t.val)^n / n.factorial)) ?_ ?_
  · intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [dist_eq_norm, picard, picard, Function.iterate_add_apply]
    refine iterate_estimate hK _ _ _ t (fun s hs => ?_) n t le_rfl
    cases k with
    | zero => simpa using mul_nonneg hM0 t.coe_nonneg
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact (step_bound hM _ _ s).trans (mul_le_mul_of_nonneg_left hs hM0)
  · simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * t.val)).const_mul (M * t.val)

/-- The pathwise equation has at most one solution. -/
theorem fixed_unique {h : SmoothStream d} {w p q : ContinuousPath (Vec d)}
    (hp : step h w p = p) (hq : step h w q = q) : p = q := by
  obtain ⟨K, hK⟩ := (drift_bounds h).2
  ext t : 1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) t) (p.continuous.sub q.continuous).continuousOn
  have he (n : ℕ) := iterate_estimate hK w p q t (C := C)
    (fun s hs => hC s ⟨zero_le, hs⟩) n t le_rfl
  simp only [Function.iterate_fixed hp, Function.iterate_fixed hq] at he
  have hl := (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * t.val)).const_mul C
  rw [mul_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hl (Eventually.of_forall he)))

/-- The Picard limit is continuous and solves the integral equation at every time. -/
theorem exists_solution (h : SmoothStream d) (w : ContinuousPath (Vec d)) :
    ∃ p : ContinuousPath (Vec d), step h w p = p ∧
      ∀ t, Tendsto (fun n => picard h w n t) atTop (𝓝 (p t)) := by
  choose p hp using fun t => cauchySeq_tendsto_of_complete (picard_cauchy h w t)
  let f (s : ℝ) := drift h (p s.toNNReal)
  let F (n : ℕ) (s : ℝ) := drift h (picard h w n s.toNNReal)
  have hc (n : ℕ) : Continuous (F n) := integrand_continuous h _
  have ht (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (f s)) :=
    ((drift_continuous h).tendsto _).comp (hp _)
  have hm : Measurable f := measurable_of_tendsto_metrizable
    (fun n => (hc n).measurable) (tendsto_pi_nhds.mpr ht)
  obtain ⟨M, hM⟩ := (drift_bounds h).1
  have he (t : ℝ≥0) : w t + (∫ s in Ioc (0 : ℝ) t.val, f s) = p t := by
    have hl := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t.val))
      (F := F) (f := f) (fun _ => M) (fun n => (hc n).aestronglyMeasurable)
      (integrable_const M) (fun n => Eventually.of_forall fun s => hM _)
      (Eventually.of_forall ht)
    have hsucc : Tendsto (fun n => picard h w (n+1) t) atTop (𝓝 (p t)) :=
      (hp t).comp (tendsto_add_atTop_nat 1)
    simp only [picard, Function.iterate_succ_apply'] at hsucc
    exact tendsto_nhds_unique (hl.const_add (w t)) hsucc
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff, uIoc]
    exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun _ => hM _)
  have hpc : Continuous p := by
    rw [← funext he]
    exact w.continuous.add (primitive hi)
  exact ⟨⟨p, hpc⟩, ContinuousPath.ext he, hp⟩

/-- The solution as a function of the entire driving path. -/
def solve (h : SmoothStream d) (w : ContinuousPath (Vec d)) :=
  (exists_solution h w).choose

theorem solve_fixed (h : SmoothStream d) (w : ContinuousPath (Vec d)) :
    step h w (solve h w) = solve h w :=
  (exists_solution h w).choose_spec.1

theorem solve_eq (h : SmoothStream d) (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    solve h w t = w t + ∫ s in Ioc (0 : ℝ) t.val, drift h (solve h w s.toNNReal) :=
  congrArg (fun p : ContinuousPath (Vec d) => p t) (solve_fixed h w).symm

theorem picard_tendsto (h : SmoothStream d) (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    Tendsto (fun n => picard h w n t) atTop (𝓝 (solve h w t)) :=
  (exists_solution h w).choose_spec.2 t

end

end SpontaneousStochasticity.Deductions.Diffusion
