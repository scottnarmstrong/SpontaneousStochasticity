module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite

/-! # The single-cube defect and its multiscale bound -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube scalarMatrix)
open Homogenization.Book.Ch02

/-- The single-cube defect is bounded by the square of the multiscale defect.
At every depth the maximum over descendants bounds the parent response. -/
theorem cubeDefect_le_multiscale_sq {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) :
    normalizedBlockResponseMax Q a (scalarMatrix s₀) ≤
      (HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 := by
  let D := normalizedBlockResponseMax Q a (scalarMatrix s₀)
  let H : ℕ → ℝ := fun l =>
    maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (l : ℤ)) a (scalarMatrix s₀)
  have hk (l : ℕ) : Q.scale - (l : ℤ) ≤ Q.scale :=
    sub_le_self _ (Int.natCast_nonneg l)
  have hD (l : ℕ) : D ≤ H l :=
    normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale_of_le
      Q (hk l) a (scalarMatrix s₀)
  have hs2 : 0 < s * (2 : ℝ) := by positivity
  have hsum : Summable (fun l => geometricWeight s 2 l * H l) := by
    simpa only [geometricWeight_eq_old] using
      (Homogenization.summable_geometricWeight_mul_of_nonneg_of_le hs2
        (fun l => maxDescendantNormalizedBlockResponseAtScale_nonneg Q (hk l) a
          (scalarMatrix s₀))
        (fun l => maxDescendantNormalizedBlockResponseAtScale_le_uniform Q (hk l) a
          (scalarMatrix s₀)))
  rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs]
  calc
    D = ∑' l : ℕ, geometricWeight s 2 l * D := by
      simp only [geometricWeight_eq_old, tsum_mul_right,
        Homogenization.tsum_geometricWeight_eq_one hs2, one_mul]
    _ ≤ ∑' l : ℕ, geometricWeight s 2 l * H l := by
      refine Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (hD l) ?_) ?_ hsum
      · rw [geometricWeight_eq_old]
        exact Homogenization.geometricWeight_nonneg l hs2.le
      · simpa only [geometricWeight_eq_old] using
          (Homogenization.summable_geometricWeight hs2).mul_right D

end SpontaneousStochasticity.Tiling
