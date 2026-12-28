module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The finite square-sum estimate for nonnegative cell bounds -/

public section

namespace SpontaneousStochasticity.Cellpair

/-- Componentwise nonnegative bounds may be summed in Euclidean norm. -/
theorem cellpair_sqrt_sum_sq_le {ι : Type*} (S : Finset ι) (p e g : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (h : ∀ i ∈ S, p i ≤ e i + g i) :
    Real.sqrt (∑ i ∈ S, (p i) ^ 2) ≤ Real.sqrt (∑ i ∈ S, (e i) ^ 2) +
      Real.sqrt (∑ i ∈ S, (g i) ^ 2) := by
  let u : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S => e i
  let v : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S => g i
  have heq (f : EuclideanSpace ℝ S) : ‖f‖ = Real.sqrt (∑ i : S, (f i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg f), EuclideanSpace.real_norm_sq_eq]
  have hnorm := norm_add_le u v
  simp only [heq, u, v, PiLp.add_apply] at hnorm
  rw [S.sum_coe_sort (fun i => (e i + g i) ^ 2), S.sum_coe_sort (fun i => (e i) ^ 2),
    S.sum_coe_sort (fun i => (g i) ^ 2)] at hnorm
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => ?_)).trans hnorm
  exact pow_le_pow_left₀ (hp i hi) (h i hi) 2

end SpontaneousStochasticity.Cellpair
