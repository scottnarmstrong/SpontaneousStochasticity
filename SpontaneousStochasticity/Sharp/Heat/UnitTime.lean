module

public import SpontaneousStochasticity.Sharp.Heat.Gaussian
import SpontaneousStochasticity.Sharp.Heat.Domination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Differentiating the heat integral at unit time -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set

noncomputable section

variable {d : ℕ}

/-- Every derivative of the unit-time average is obtained by differentiating
the translated density. -/
theorem derivative_unit_heat (g : Vec d → ℝ) (hg : Continuous g)
    (B : ℝ) (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B*(1+‖y‖)) (n : ℕ) :
    iteratedFDeriv ℝ n (heat 1 g) = fun x =>
      ∫ y, g y • iteratedFDeriv ℝ n unitKernel (x-y) := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      heat_eq_density 1 zero_lt_one g hg.measurable, Real.toNNReal_one, mul_one,
      density_one_eq]
    let L := (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).symm.toLinearIsometry
    refine (L.integral_comp_comm (μ := volume) (fun y => unitKernel (x-y) * g y)).symm.trans ?_
    congr 1
    funext y
    rw [mul_comm, ← smul_eq_mul, map_smul]
    rfl
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (derivative_integral g hg B hB hgb n x).fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let _ : NormedAddCommGroup (Vec d [×n]→L[ℝ] ℝ) := ContinuousMultilinearMap.normedAddCommGroup
    let _ : NormedAddCommGroup (Vec d →L[ℝ] Vec d [×n]→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => Vec d) ℝ).symm.toLinearIsometry
    refine (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := volume) L
      (fun y => g y • fderiv ℝ (iteratedFDeriv ℝ n unitKernel) (x-y))).symm.trans ?_
    congr 1

/-- Linear growth is enough for smoothness at positive unit time. -/
theorem smooth_unit_heat (g : Vec d → ℝ) (hg : Continuous g)
    (B : ℝ) (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B*(1+‖y‖)) :
    ContDiff ℝ (⊤ : ℕ∞) (heat 1 g) := by
  have hd (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (heat 1 g)) := by
    rw [derivative_unit_heat g hg B hB hgb]
    exact fun x => (derivative_integral g hg B hB hgb n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (hd n).continuous, fun n _ => hd n⟩

/-- At the origin, the derivative bound depends only on the linear growth
constant of the datum and the derivative order. -/
theorem derivative_at_origin_bound (d n : ℕ) :
    ∃ C : ℝ, ∀ (g : Vec d → ℝ), Continuous g → ∀ B : ℝ, 0 ≤ B →
      (∀ y, |g y| ≤ B*(1+‖y‖)) →
      ‖iteratedFDeriv ℝ n (heat 1 g) 0‖ ≤ C*B := by
  obtain ⟨b,hi,hb⟩ := kernel_majorant n (0 : Vec d)
  refine ⟨∫ y, b y, fun g hg B hB hgb => ?_⟩
  rw [derivative_unit_heat g hg B hB hgb, mul_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul B)
  refine ae_of_all _ fun y => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hgb y) (norm_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb 0 (Metric.mem_ball_self zero_lt_one) y) hB)

end
end SpontaneousStochasticity.Sharp.Heat
