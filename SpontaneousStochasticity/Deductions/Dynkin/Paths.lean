module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
public import MarkovProcess.Path.Stopping
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import Mathlib.Analysis.ODE.Gronwall

/-! # Causality and the finite variation part of the diffusion -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

/-- The column drift inherits smoothness and compact support from the stream. -/
theorem drift_regular (h : SmoothStream d) :
    ContDiff ℝ (⊤ : ℕ∞) (drift h) ∧ HasCompactSupport (drift h) :=
  ⟨(streamVelocity_smooth_compact_divergence_free h).1,
    (streamVelocity_smooth_compact_divergence_free h).2.1⟩

theorem smooth_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
    |>.bounded_above_of_compact_support (hc.fderiv ℝ)
  exact ⟨⟨K, (norm_nonneg _).trans (hK 0)⟩,
    lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) hK⟩

/-- Integrated drift, extended by oriented integration to real times. -/
@[expose] def offset (h : SmoothStream d) (v : W) (s : ℝ) : Vec d :=
  ∫ r in (0 : ℝ)..s, drift h (v r.toNNReal)

theorem offset_deriv (h : SmoothStream d) (v : W) (s : ℝ) :
    HasDerivAt (offset h v) (drift h (v s.toNNReal)) s := by
  have hc := (drift_regular h).1.continuous.comp (v.continuous.comp continuous_real_toNNReal)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem offset_bound {h : SmoothStream d} {B : ℝ} (hb : ∀ x, ‖drift h x‖ ≤ B)
    (v : W) (t : ℝ≥0) : ‖offset h v t‖ ≤ B * t := by
  rw [offset, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
  simpa only [Real.volume_real_Ioc, sub_zero, max_eq_left (show (0 : ℝ) ≤ t from t.2)] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun s : ℝ =>
      drift h (v s.toNNReal)) (measure_Ioc_lt_top (a := 0) (b := (t : ℝ)))
      (fun s _ => hb _)

/-- The pathwise equation and pushforward description in oriented integral form. -/
structure Solution (h : SmoothStream d) (ν : Ioi (0 : ℝ)) (L : Family d)
    (X : W → W) : Prop where
  meas : Measurable X
  eqn : ∀ w (t : ℝ≥0), X w t = w t + offset h (X w) t
  law : ∀ x, (L x).toMeasure = (Brown.brownianPathLaw ν x).toMeasure.map X

theorem solution_exists {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d}
    (hL : IsDiffusion h ν L) : ∃ X, Solution h ν L X := by
  obtain ⟨X, hm, he, hl⟩ := hL
  refine ⟨X, hm, fun w t => ?_, hl⟩
  rw [offset, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2), he w t]
  rfl

variable {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d} {X : ContinuousPath (Vec d) → ContinuousPath (Vec d)}

/-- Uniqueness up to a deterministic time follows by Gronwall on the drift difference. -/
theorem Solution.agree (H : Solution h ν L X) (w v : W) (t : ℝ≥0)
    (hw : ∀ s ≤ t, w s = v s) : X w t = X v t := by
  obtain ⟨K, hk⟩ := smooth_lipschitz (drift_regular h).1 (drift_regular h).2
  let F := fun s => offset h (X w) s - offset h (X v) s
  let G := fun s : ℝ => drift h (X w s.toNNReal) - drift h (X v s.toNNReal)
  have hd (s : ℝ) : HasDerivAt F (G s) s :=
    (offset_deriv h (X w) s).sub (offset_deriv h (X v) s)
  have hb (s : ℝ) (hs : s ∈ Ico 0 (t : ℝ)) : ‖G s‖ ≤ K * ‖F s‖ := by
    refine (hk.norm_sub_le _ _).trans ?_
    rw [H.eqn w, H.eqn v, hw _ (Real.toNNReal_le_iff_le_coe.mpr hs.2.le),
      add_sub_add_left_eq_sub, Real.coe_toNNReal s hs.1]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [F, offset]) hb t (right_mem_Icc.mpr t.2)
  rw [H.eqn w, H.eqn v, hw t le_rfl, sub_eq_zero.mp hz]

/-- Restricting the driver to its past leaves the present solution unchanged. -/
theorem Solution.stopped (H : Solution h ν L X) (w : W) (t : ℝ≥0) :
    X (ContinuousPath.stoppedPath t w) t = X w t :=
  H.agree _ _ _ (ContinuousPath.stoppedPath_apply_of_le t w)

end

end SpontaneousStochasticity.Deductions.Dynkin
