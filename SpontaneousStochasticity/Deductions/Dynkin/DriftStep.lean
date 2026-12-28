module

public import SpontaneousStochasticity.Deductions.Dynkin.Paths
public import SpontaneousStochasticity.Deductions.Dynkin.Noise
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # The drift term in a one-step Taylor expansion -/

public section

namespace SpontaneousStochasticity.Deductions.Dynkin

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}
local notation "W" => ContinuousPath (Vec d)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

theorem shift_error (f : Test) {K : ℝ≥0} (hk : LipschitzWith K (fderiv ℝ f))
    (x y v : Vec d) :
    ‖f (y + v) - f y - fderiv ℝ f x v‖ ≤ K * (‖y - x‖ + ‖v‖) * ‖v‖ := by
  let F : ℝ → ℝ := (fun s : ℝ => f (y + s • v)) - (fun s : ℝ => s * fderiv ℝ f x v)
  let D : ℝ → ℝ := fun s => (fderiv ℝ f (y + s • v) - fderiv ℝ f x) v
  have hd (s : ℝ) : HasDerivAt F (D s) s := by
    have hl : HasDerivAt (fun r : ℝ => y + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add y
    have hf := (f.contDiff.differentiable (by simp) (y + s • v)).hasFDerivAt
    simpa [F, D, Function.comp_def, Pi.sub_apply] using (hf.comp_hasDerivAt s hl).sub ((hasDerivAt_id s).mul_const (fderiv ℝ f x v))
  have hb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖D s‖ ≤ K * (‖y - x‖ + ‖v‖) * ‖v‖ := by
    calc
      ‖D s‖ ≤ ‖fderiv ℝ f (y + s • v) - fderiv ℝ f x‖ * ‖v‖ :=
        (fderiv ℝ f (y + s • v) - fderiv ℝ f x).le_opNorm v
      _ ≤ K * ‖y + s • v - x‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hk.norm_sub_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        rw [show y + s • v - x = (y - x) + s • v by abel]
        refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hs.2.le
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hd s).hasDerivWithinAt) hb
  simpa [F, Pi.sub_apply, sub_right_comm] using he

variable {h : SmoothStream d} {ν : Ioi (0 : ℝ)} {L : Family d} {X : ContinuousPath (Vec d) → ContinuousPath (Vec d)}

/-- The integrated drift differs from the frozen drift by its integrated
Lipschitz variation along the solution. -/
theorem offset_error (v : W) (x : Vec d) (t : ℝ≥0) :
    ‖offset h v t - (t : ℝ) • drift h x‖ ≤
      ∫ s in Ioc (0 : ℝ) t.val, ‖drift h (v s.toNNReal) - drift h x‖ := by
  let g : ℝ → Vec d := fun s => drift h (v s.toNNReal)
  have hg : Continuous g := (drift_regular h).1.continuous.comp
    (v.continuous.comp continuous_real_toNNReal)
  have he : offset h v t - (t : ℝ) • drift h x =
      ∫ s in (0 : ℝ)..(t : ℝ), (g s - drift h x) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, offset]
  rw [he, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
  exact norm_integral_le_integral_norm _
 
/-- The displacement from the starting point is bounded in mean by the
Brownian first moment plus the bounded drift displacement. -/
theorem displacement (H : Solution h ν L X) {B : ℝ} (hb : ∀ y, ‖drift h y‖ ≤ B)
    (x : Vec d) (t : ℝ≥0) :
    Integrable (fun w : W => ‖(X w t : Vec d) - x‖) (Brown.brownianPathLaw ν x).toMeasure ∧
    (∫ w : W, ‖(X w t : Vec d) - x‖ ∂(Brown.brownianPathLaw ν x).toMeasure) ≤ spread d ν t + B * t := by
  let μ := (Brown.brownianPathLaw ν x).toMeasure
  have hm' : Measurable (fun w : W => X w t - x) :=
    ((ContinuousPath.continuous_eval t).measurable.comp H.meas).sub measurable_const
  have hm : Measurable (fun w : W => ‖(X w t : Vec d) - x‖) := hm'.norm
  have hp (w : W) : ‖(X w t : Vec d) - x‖ ≤ ‖w t - x‖ + B * t := by
    rw [H.eqn w, show w t + offset h (X w) t - x = (w t - x) + offset h (X w) t by abel]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (offset_bound hb (X w) t))
  have hi := (noise_moment ν x t).1.add (integrable_const (μ := μ) (B * t.val))
  have hI : Integrable (fun w : W => ‖(X w t : Vec d) - x‖) μ :=
    hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => by
      change ‖‖(X w t : Vec d) - x‖‖ ≤ ‖w t - x‖ + B * t
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hp w)
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ w : W, (‖w t - x‖ + B * t) ∂μ :=
      integral_mono hI hi hp
    _ = _ := by
      rw [integral_add (noise_moment ν x t).1 (integrable_const _),
        (noise_moment ν x t).2, integral_const, probReal_univ, one_smul]

end

end SpontaneousStochasticity.Deductions.Dynkin
