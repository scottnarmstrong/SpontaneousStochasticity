module

public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Ambient.ScalarMatrix
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric

/-! # Multiscale defect and relative ellipticity

The ellipticity quantities here use the Euclidean operator norms in the
public Chapter 2 definitions.
-/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat TriadicCube scalarMatrix)
open Homogenization.Book.Ch02

variable {d : ℕ}

/-- The sum of the upper and inverse lower ellipticity relative to the reference scalar. -/
@[expose] noncomputable def relativeCoarseEllipticity (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s : ℝ) (s₀ : {r : ℝ // 0 < r}) : ℝ :=
  (s₀ : ℝ)⁻¹ * LambdaSq Q s (.finite 1) a + (s₀ : ℝ) * (lambdaSq Q s (.finite 1) a)⁻¹

/-- The squared defect is the geometrically weighted sum of the
largest normalized doubled responses at successive depths. -/
theorem cutoff_defect_sq_eq_tsum [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) :
    (HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 =
      ∑' l : ℕ, (1 - Real.rpow 3 (-s * 2)) * Real.rpow 3 (-s * 2 * (l : ℝ)) *
        maxDescendantNormalizedBlockResponseAtScale Q
          (Q.scale - (l : ℤ)) a (scalarMatrix s₀) :=
  homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs a (scalarMatrix s₀)

/-- For each uniform bound on the unweighted responses, one geometric tail
bound works for every sequence satisfying that bound. -/
theorem coarse_geometric_sum_tail_le {s q C : ℝ} (hsq : 0 < s * q)
    (H : ℕ → ℝ) (hH : ∀ l, 0 ≤ H l) (hC : ∀ l, H l ≤ C) (N : ℕ) :
    (∑' l : ℕ, geometricWeight s q (l + N) * H (l + N)) ≤
      Real.rpow 3 (-s * q * (N : ℝ)) * C := by
  have he (l : ℕ) : geometricWeight s q (l + N) =
      Real.rpow 3 (-s * q * (N : ℝ)) * geometricWeight s q l := by
    unfold geometricWeight
    have hexp : -s * q * ((l + N : ℕ) : ℝ) = -s * q * (N : ℝ) + -s * q * (l : ℝ) := by
      push_cast
      ring
    have hmul : Real.rpow 3 (-s * q * (N : ℝ) + -s * q * (l : ℝ)) =
        Real.rpow 3 (-s * q * (N : ℝ)) * Real.rpow 3 (-s * q * (l : ℝ)) :=
      Real.rpow_add (by norm_num) _ _
    rw [hexp, hmul]
    ring
  simp_rw [he, mul_assoc]
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  have hsum : Summable (fun l : ℕ =>
      Homogenization.geometricWeight s q l * H (l + N)) :=
    Homogenization.summable_geometricWeight_mul_of_nonneg_of_le hsq
      (fun l => hH (l + N)) (fun l => hC (l + N))
  calc
    _ ≤ ∑' l : ℕ, Homogenization.geometricWeight s q l * C :=
      hsum.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (hC (l + N))
        (Homogenization.geometricWeight_nonneg l hsq.le))
        ((Homogenization.summable_geometricWeight hsq).mul_right C)
    _ = C := by rw [tsum_mul_right, Homogenization.tsum_geometricWeight_eq_one hsq, one_mul]

end SpontaneousStochasticity.CoarseObservables
