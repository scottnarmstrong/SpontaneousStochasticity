module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Stopped.Terminal
import SpontaneousStochasticity.PathResults.Occupation.Main
import SpontaneousStochasticity.Brown.StoppingGeometry
import MarkovProcess.Path.OptionalStopping

/-! # Discounted Dynkin tests up to a bounded stopping time

Restart on each event in the past gives the martingale identity. The bounded
stopping theorem samples this martingale at the dyadic ceilings of the stop.
-/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Interior

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set Filter
open Brown PathResults TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

variable {L : Family d} {a : ℝ} {u g : Vec d → ℝ}

/-- The discounted terminal value plus the accumulated discounted source. -/
noncomputable def payoff (a : ℝ) (u g : Vec d → ℝ) (t : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ℝ :=
  Real.exp (-a * (t : ℝ)) * u (w t) +
    ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-a * s) * g (w s.toNNReal)

theorem payoff_continuous (hu : Continuous u) (hg : Continuous g)
    (a : ℝ) (w : ContinuousPath (Vec d)) :
    Continuous fun t => payoff a u g t w := by
  have hc : Continuous fun s : ℝ => Real.exp (-a * s) * g (w s.toNNReal) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (w.continuous.comp continuous_real_toNNReal))
  exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    (hu.comp w.continuous)).add
      ((intervalIntegral.continuous_primitive hc.intervalIntegrable 0).comp NNReal.continuous_coe)

theorem payoff_bound (ha : 0 ≤ a) {A B : ℝ} (hu : ∀ x, ‖u x‖ ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ B) {s t : ℝ≥0} (hst : s ≤ t) (w : ContinuousPath (Vec d)) :
    ‖payoff a u g s w‖ ≤ A + (t : ℝ) * B := by
  refine (norm_add_le _ _).trans (add_le_add ?_
    (brownian_bounded_stopped_interval ha ((norm_nonneg _).trans (hg 0)) hg w hst))
  rw [norm_mul]
  exact (mul_le_mul (brownian_exp_discount_norm_le_one ha s.coe_nonneg) (hu _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem payoff_at_stop_measurable (hu : Measurable u) (hg : Measurable g)
    {V : Set (Vec d)} (hV : IsOpen V) (t : ℝ≥0) :
    Measurable (fun w => payoff a u g (ContinuousPath.exitTimeTrunc V t w) w) := by
  let S := ContinuousPath.exitTimeTrunc V t
  have hstop := ContinuousPath.isStoppingTime_exitTimeTrunc V hV t
  have hSm := ContinuousPath.measurable_of_isStoppingTime S hstop
  have hSe := ContinuousPath.measurable_eval_stoppingTime_borel S hstop
  have hExp : Measurable (fun w => Real.exp (-a * (S w : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp hSm))
  exact (hExp.mul (hu.comp hSe)).add (brownian_measurable_stopped_interval hg a S hSm)

private theorem payoff_adapted (hu : Continuous u) (hg : Continuous g) (a : ℝ) :
    StronglyAdapted ContinuousPath.canonicalFiltration (payoff a u g) := by
  have he : payoff a u g = stoppedPotentialProcess ⊤ a ⟨u, hu⟩ ⟨g, hg⟩ := by
    funext t w
    have ht : ContinuousPath.exitTimeTrunc univ t w = t := by
      apply ENNReal.coe_injective
      have hh : (ContinuousPath.exitTimeTrunc univ t w : ℝ≥0∞) =
          min (ContinuousPath.exitTime univ w) (t : ℝ≥0∞) :=
        ContinuousPath.coe_exitTimeTrunc _ _ _
      rw [hh, (ContinuousPath.exitTime_eq_top_iff univ w).2 (fun _ => trivial), min_eq_right le_top]
    unfold stoppedPotentialProcess
    change payoff a u g t w = payoff a u g (ContinuousPath.exitTimeTrunc univ t w) w
    rw [ht]
  rw [he]
  exact Stopped.stoppedPotentialProcess_adapted fun _ h => (h (mem_univ _)).elim

private theorem payoff_split (hg : Continuous g) (a : ℝ) (u : Vec d → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (w : ContinuousPath (Vec d)) :
    payoff a u g t w = payoff a u g s w + Real.exp (-a * (s : ℝ)) *
      (payoff a u g (t - s) (ContinuousPath.shift s w) - u (w s)) := by
  let q (v : ℝ) := Real.exp (-a * v) * g (w v.toNNReal)
  have hc : Continuous q := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hg.comp (w.continuous.comp continuous_real_toNNReal))
  have htail : Real.exp (-a * (s : ℝ)) *
        (∫ v in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), Real.exp (-a * v) * g (w (s + v.toNNReal))) =
      ∫ v in (s : ℝ)..(t : ℝ), q v := by
    rw [← intervalIntegral.integral_const_mul]
    trans ∫ v in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), q (v + (s : ℝ))
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (t - s).coe_nonneg] at hv
      have he : (v + (s : ℝ)).toNNReal = s + v.toNNReal := by
        rw [add_comm, Real.toNNReal_add s.coe_nonneg hv.1, Real.toNNReal_coe]
      dsimp only [q]
      rw [he, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [intervalIntegral.integral_comp_add_right q (s : ℝ), zero_add, NNReal.coe_sub hst,
        sub_add_cancel]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (s : ℝ)) (hc.intervalIntegrable (s : ℝ) (t : ℝ)) (μ := volume)
  have he : Real.exp (-a * (t : ℝ)) =
      Real.exp (-a * (s : ℝ)) * Real.exp (-a * ((t - s : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add, NNReal.coe_sub hst]
    congr 1
    ring
  simp only [payoff, ContinuousPath.shift_apply, add_tsub_cancel_of_le hst]
  rw [he, mul_sub, mul_add, htail]
  unfold q at *
  linarith only [hsplit]

/-- Deterministic Dynkin identities at every start imply the discounted martingale. -/
theorem payoff_martingale (hL : markovFamily L) (ha : 0 < a)
    (hu : Continuous u) (hg : Continuous g) {A B : ℝ}
    (huB : ∀ x, ‖u x‖ ≤ A) (hgB : ∀ x, ‖g x‖ ≤ B)
    (he : ∀ x t, u x = ∫ w, payoff a u g t w ∂(L x).toMeasure) (x : Vec d) :
    Martingale (payoff a u g) ContinuousPath.canonicalFiltration (L x).toMeasure := by
  let μ := (L x).toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let X := payoff a u g
  have had := payoff_adapted hu hg a
  have hm (t) : Measurable (X t) := ((had t).mono (F.le t)).measurable
  have hb (t : ℝ≥0) := payoff_bound ha.le huB hgB (le_refl t)
  have hi (t) : Integrable (X t) μ :=
    Integrable.of_bound (hm t).aestronglyMeasurable _ (ae_of_all _ (hb t))
  refine ⟨had, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable
  intro D hD _
  let Y := X (t - s) ∘ ContinuousPath.shift s
  let U := fun w : ContinuousPath (Vec d) => u (w s)
  have hy : Integrable Y μ := Integrable.of_bound
    ((hm _).comp (ContinuousPath.measurable_shift_fixed s)).aestronglyMeasurable _
    (ae_of_all _ fun w => hb (t - s) (ContinuousPath.shift s w))
  have hv : Integrable U μ := Integrable.of_bound
    (hu.measurable.comp (ContinuousPath.measurable_coordinateProcess s)).aestronglyMeasurable _
    (ae_of_all _ fun w => huB (w s))
  have hr : (∫ w in D, Y w ∂μ) = ∫ w in D, U w ∂μ :=
    (Occupation.setIntegral_shift hL x s hD (hm _) (hb (t - s))).trans
      (integral_congr_ae (ae_of_all _ fun w => (he (w s) _).symm))
  symm
  trans ∫ w in D, X s w + Real.exp (-a * (s : ℝ)) * (Y w - U w) ∂μ
  · exact integral_congr_ae (ae_of_all _ (payoff_split hg a u hst))
  rw [integral_add (hi s).integrableOn ((show Integrable (fun w => Y w - U w) μ from hy.sub hv).const_mul _).integrableOn,
    integral_const_mul, integral_sub hy.integrableOn hv.integrableOn, hr, sub_self, mul_zero,
    add_zero]

/-- The expected discounted payoff at a truncated exit equals its initial value. -/
theorem stopped_payoff (hL : markovFamily L) (ha : 0 < a)
    (hu : Continuous u) (hg : Continuous g) (huc : HasCompactSupport u)
    (hgc : HasCompactSupport g)
    (he : ∀ x t, u x = ∫ w, payoff a u g t w ∂(L x).toMeasure)
    {V : Set (Vec d)} (hV : IsOpen V) (x : Vec d) (t : ℝ≥0) :
    u x = ∫ w, payoff a u g (ContinuousPath.exitTimeTrunc V t w) w ∂(L x).toMeasure := by
  obtain ⟨A, huB⟩ := huc.exists_bound_of_continuous hu
  obtain ⟨B, hgB⟩ := hgc.exists_bound_of_continuous hg
  exact (he x 0).trans (integral_stoppedValue_eq_of_locallyBounded
    (payoff_martingale hL ha hu hg huB hgB he x)
    (fun v => ⟨A + (v : ℝ) * B, fun _ hs => payoff_bound ha.le huB hgB hs⟩)
    (fun w _ => (payoff_continuous hu hg a w).continuousWithinAt)
    (ContinuousPath.isStoppingTime_exitTimeTrunc V hV t)
    (ContinuousPath.exitTimeTrunc_le V t)).symm

end SpontaneousStochasticity.Deductions.Interior
