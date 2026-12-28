module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.UnitTime
import SpontaneousStochasticity.Sharp.Heat.Comparison
import SpontaneousStochasticity.Sharp.Heat.Product
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Positive-time smoothing with a Lipschitz bound -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

private theorem rescale (g : Vec d →ᵇ ℝ) (r : ℝ) (hr : 0 < r) (x z : Vec d) :
    heat 1 (fun y => g (x+r • y)) z = heat (r^2) g (x+r • z) := by
  rw [heat_eq_standard 1 (fun y => g (x+r • y)) (g.continuous.comp (by fun_prop)).measurable,
    heat_eq_standard _ _ g.continuous.measurable]
  have hs : Real.sqrt (2 * (r^2).toNNReal : NNReal) =
      r * Real.sqrt (2 * (1:ℝ).toNNReal : NNReal) := by
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg r), Real.toNNReal_one,
      mul_one]
    rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [hs]
  congr 1
  funext y
  rw [smul_add, ← mul_smul, add_assoc]

/-- At every positive scale, convolution with the heat kernel smooths a bounded
continuous function to all orders. -/
theorem smooth_heat (g : Vec d →ᵇ ℝ) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (heat (r^2) g) := by
  have he : heat (r^2) g = heat 1 (fun y => g (0+r • y)) ∘ (fun z => r⁻¹ • z) := by
    funext z
    rw [Function.comp_apply, rescale g r hr, smul_inv_smul₀ hr.ne', zero_add]
  rw [he]
  refine (smooth_unit_heat _ (g.continuous.comp (by fun_prop)) ‖g‖ (norm_nonneg _) ?_).comp
    (by fun_prop)
  intro y
  exact (g.norm_coe_le_norm _).trans
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))

private theorem centered_heat (g : Vec d →ᵇ ℝ) (r : ℝ) (hr : 0 < r) (x : Vec d) :
    heat 1 (fun y => g (x+r • y) - g x) =
      fun z => heat (r^2) g (x+r • z) - g x := by
  funext z
  have he := heat_sub_eq (fun y => g (x+r • y)) (fun _ => g x)
    (g.continuous.comp (by fun_prop)) continuous_const ‖g‖ ‖g‖
    (fun _ => g.norm_coe_le_norm _) (fun _ => g.norm_coe_le_norm _) 1 z
  rw [rescale g r hr, show heat 1 (fun _ : Vec d => g x) z = g x by simp [heat]] at he
  exact he.symm

private theorem scale_derivative (f : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (r : ℝ) (hr : 0 < r) (x : Vec d) (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n (fun z => f (x+r • z) - a) 0‖ =
      r^n * ‖iteratedFDeriv ℝ n f x‖ := by
  let F := fun w => f (x+w)
  have hF : ContDiff ℝ n F := (hf.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have hd : ContDiff ℝ n (fun z : Vec d => F (r • z)) :=
    hF.comp (by fun_prop)
  change ‖iteratedFDeriv ℝ n ((fun z => F (r • z)) - (fun _ => a)) 0‖ = _
  rw [iteratedFDeriv_sub hd contDiff_const, iteratedFDeriv_const_of_ne (by omega), sub_zero,
    iteratedFDeriv_comp_const_smul r hF]
  simp only [smul_zero, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le n)]
  unfold F
  rw [iteratedFDeriv_comp_add_left, add_zero]

private theorem centered_bound (g : Vec d →ᵇ ℝ) (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hg : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) (x y : Vec d) :
    |g (x+r • y) - g x| ≤ (d*K*r)*(1+‖y‖) := by
  refine (hg _ _).trans ?_
  rw [euclideanDist, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (euclideanNorm_le_dimension_mul_norm _) hK).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  calc
    _ = d*K*r*‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The scaled positive-order derivatives through order four cost only the
Lipschitz constant times the smoothing radius. -/
theorem smoothing (d : ℕ) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ r K : ℝ, 0 < r → 0 ≤ K → ∀ g : Vec d →ᵇ ℝ,
      (∀ x y, |g x - g y| ≤ K * euclideanDist x y) →
      scaledDerivatives r (C*K*r) (heat (r^2) g) := by
  choose A hA using derivative_at_origin_bound d
  refine ⟨∑ i ∈ Finset.range 5, |A i| * d, ?_⟩
  intro C hC r K hr hK g hg
  have hf := smooth_heat g r hr
  refine ⟨hf, fun n hn hn4 x => ?_⟩
  have h := hA n (fun y => g (x+r • y) - g x)
    ((g.continuous.comp (by fun_prop)).sub continuous_const) (d*K*r) (by positivity)
    (centered_bound g r K hr hK hg x)
  rw [centered_heat g r hr, scale_derivative _ hf r hr x _ n hn] at h
  have hAC : A n * d ≤ C := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg d))
      (le_trans ?_ hC)
    exact Finset.single_le_sum (f := fun i => |A i| * d) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  refine h.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hK) hr.le

end
end SpontaneousStochasticity.Sharp.Heat
