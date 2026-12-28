module

public import SpontaneousStochasticity.Sharp.Heat.Gaussian
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integrable bounds for translated Gaussian derivatives -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set

noncomputable section

variable {d : ℕ}

private theorem weight_ratio (x z y : Vec d) (hz : z ∈ Metric.ball x 1) :
    1+‖y‖ ≤ (2+‖x‖)*(1+‖z-y‖) := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have ha := norm_sub_le z (z-y)
  rw [sub_sub_cancel] at ha
  have hb := norm_add_le (z-x) x
  rw [sub_add_cancel] at hb
  nlinarith [norm_nonneg (z-y), mul_nonneg (norm_nonneg x) (norm_nonneg (z-y))]

/-- Every derivative of the translated kernel has a common integrable bound
on a ball of translations, even with one extra power of the distance. -/
theorem kernel_majorant (n : ℕ) (x : Vec d) :
    ∃ b : Vec d → ℝ, Integrable b ∧ ∀ z ∈ Metric.ball x 1, ∀ y,
      (1+‖y‖)*‖iteratedFDeriv ℝ n unitKernel (z-y)‖ ≤ b y := by
  let k := Module.finrank ℝ (Vec d) + 1
  obtain ⟨C,hC⟩ := kernel_decay (d := d) n (k+1)
  have hi : Integrable (fun y : Vec d => (1+‖y‖)^(-(k : ℝ))) := by
    apply integrable_one_add_norm
    simp [k]
  refine ⟨_, hi.const_mul ((2+‖x‖)^(k+1)*C), ?_⟩
  intro z hz y
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ = (1+‖y‖)^(k+1)*‖iteratedFDeriv ℝ n unitKernel (z-y)‖ := by ring
    _ ≤ ((2+‖x‖)*(1+‖z-y‖))^(k+1)*‖iteratedFDeriv ℝ n unitKernel (z-y)‖ := by
      gcongr
      exact weight_ratio x z y hz
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- Multiplication by a datum of at most linear growth preserves the local
integrable bound. -/
theorem weighted_majorant (n : ℕ) (x : Vec d) (g : Vec d → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ y, |g y| ≤ B*(1+‖y‖)) :
    ∃ b : Vec d → ℝ, Integrable b ∧ ∀ z ∈ Metric.ball x 1, ∀ y,
      ‖g y • iteratedFDeriv ℝ n unitKernel (z-y)‖ ≤ b y := by
  obtain ⟨b,hi,hb⟩ := kernel_majorant n x
  refine ⟨_,hi.const_mul B, fun z hz y => ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z hz y) hB)

/-- Differentiation of a translated Gaussian derivative against a fixed
continuous datum of at most linear growth. -/
theorem derivative_integral (g : Vec d → ℝ) (hg : Continuous g)
    (B : ℝ) (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B*(1+‖y‖)) (n : ℕ) (x : Vec d) :
    HasFDerivAt (fun z => ∫ y, g y • iteratedFDeriv ℝ n unitKernel (z-y))
      (∫ y, g y • fderiv ℝ (iteratedFDeriv ℝ n unitKernel) (x-y)) x := by
  let _ : NormedAddCommGroup (Vec d [×n]→L[ℝ] ℝ) := ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (Vec d →L[ℝ] Vec d [×n]→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let f := iteratedFDeriv ℝ n (unitKernel : Vec d → ℝ)
  have hc : Continuous f := smooth_kernel.continuous_iteratedFDeriv (by simp)
  have hd : Differentiable ℝ f := smooth_kernel.differentiable_iteratedFDeriv
    (by exact_mod_cast ENat.natCast_lt_top n)
  have hf : Continuous (fderiv ℝ f) := by
    unfold f
    rw [fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Vec d) ℝ).continuous.comp
      (smooth_kernel.continuous_iteratedFDeriv (by simp))
  obtain ⟨b,hi,hb⟩ := weighted_majorant n x g B hB hgb
  obtain ⟨b',hi',hb'⟩ := weighted_majorant (n+1) x g B hB hgb
  have hm (z : Vec d) : Continuous (fun y => g y • f (z-y)) :=
    hg.smul (hc.comp (by fun_prop))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z y => g y • f (z-y)) (F' := fun z y => g y • fderiv ℝ f (z-y))
    (bound := b') (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ hi' ?_
  · exact Filter.Eventually.of_forall fun z => (hm z).aestronglyMeasurable
  · exact hi.mono' (hm x).aestronglyMeasurable
      (ae_of_all _ (hb x (Metric.mem_ball_self zero_lt_one)))
  · exact (hg.smul (hf.comp (by fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun y z hz => ?_
    have h := hb' z hz y
    rw [norm_smul] at h
    rw [norm_smul, norm_fderiv_iteratedFDeriv]
    exact h
  · refine ae_of_all _ fun y z _ => ?_
    have h := (hd (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.const_smul (g y)

end
end SpontaneousStochasticity.Sharp.Heat
