module

public import SpontaneousStochasticity.Sharp.Flip.Density
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Flip.Tails

/-! # A Gaussian envelope valid for all comparison times -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory Set

noncomputable section

variable {d : ℕ}

/-- The spatial Gaussian density is measurable. -/
theorem density_measurable (s : ℝ) : Measurable (density (d := d) s) := by
  unfold density
  exact Finset.measurable_prod _ fun i _ =>
    (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

private theorem norm_sq_add_le (x y : Vec d) :
    euclideanNorm (x + y) ^ 2 ≤ 2 * euclideanNorm x ^ 2 + 2 * euclideanNorm y ^ 2 := by
  simp only [euclideanNorm_sq, vecNormSq, vecDot, Pi.add_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i - y i)]

end

end SpontaneousStochasticity.Sharp.Flip
