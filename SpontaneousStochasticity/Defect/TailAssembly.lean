module

public import SpontaneousStochasticity.Defect.FineDefect
public import Homogenization.Besov.Basic
import SpontaneousStochasticity.Tiling.Subadditivity
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite

/-! # Deterministic assembly of the coarse and fine defect contributions -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (TriadicCube scalarMatrix descendantsAtDepth)
open Homogenization.Book.Ch02
open CoarseObservables (relativeCoarseEllipticity)

variable {d : ℕ} [NeZero d]

/-- At the root of a good tile the cap (2M) leaves the defect unchanged. -/
theorem finiteCutoff_truncation_eq_of_ellipticity (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {M : ℝ} (hM : 0 ≤ M)
    (hQ : relativeCoarseEllipticity Q F (1 / 48) s₀ ≤ M) :
    min (normalizedBlockResponseMax Q F (scalarMatrix s₀)) (2 * M) =
      normalizedBlockResponseMax Q F (scalarMatrix s₀) := by
  have hd := finiteCutoff_depth_defect_le_ellipticity Q F s₀ 0
  have hself : maxDescendantNormalizedBlockResponseAtScale Q Q.scale F (scalarMatrix s₀) =
      normalizedBlockResponseMax Q F (scalarMatrix s₀) := by
    simp [maxDescendantNormalizedBlockResponseAtScale, finsetSupReal]
  norm_num only [Nat.cast_zero, Int.ofNat_eq_natCast, sub_zero, zero_div,
    Real.rpow_zero, one_mul] at hd
  rw [hself] at hd
  exact min_eq_left (hd.trans (hQ.trans (by linarith only [hM])))

/-- On the common good event for the tiles, subadditivity controls the
parent defect by the very same average to which concentration is applied. -/
theorem finiteCutoff_defect_le_average_truncated (Q : TriadicCube d) (j : ℕ)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {M : ℝ} (hM : 0 ≤ M)
    (hgood : ∀ R ∈ descendantsAtDepth Q j, relativeCoarseEllipticity R F (1 / 48) s₀ ≤ M) :
    normalizedBlockResponseMax Q F (scalarMatrix s₀) ≤
      Homogenization.descendantsAverage Q j
        (fun R => min (normalizedBlockResponseMax R F (scalarMatrix s₀)) (2 * M)) := by
  have h := Tiling.cubeDefect_le_descendantsAverage Q j F (scalarMatrix s₀)
  refine h.trans_eq ?_
  simp only [Homogenization.descendantsAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  exact (finiteCutoff_truncation_eq_of_ellipticity R F s₀ hM (hgood R hR)).symm

/-- A bound on the depthwise coarse maxima combines with the weighted
fine tail on the parent. The geometric weights of the coarse prefix sum
to at most one. -/
theorem finiteCutoff_defect_sq_le_coarse_add_fine (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hcoarse : ∀ j < N,
      maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (j : ℤ)) F
        (scalarMatrix s₀) ≤ A) :
    (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) F (scalarMatrix s₀)) ^ 2 ≤
      A + ((1 - (3 : ℝ) ^ (-(1 / 16 : ℝ))) / (1 - (3 : ℝ) ^ (-(1 / 48 : ℝ)))) *
        (3 : ℝ) ^ (-(N : ℝ) / 48) * relativeCoarseEllipticity Q F (1 / 48) s₀ := by
  let w := geometricWeight (1 / 32) 2
  let D (j : ℕ) := maxDescendantNormalizedBlockResponseAtScale Q
    (Q.scale - (j : ℤ)) F (scalarMatrix s₀)
  let f (j : ℕ) := w j * D j
  have hf : Summable f :=
    summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale Q F
      (scalarMatrix s₀) (by norm_num)
  have hw (j : ℕ) : 0 ≤ w j := by
    rw [show w j = geometricWeight (1 / 32) 2 j from rfl, geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg j (by norm_num)
  have hwSum : Summable (fun j => w j) := by
    simpa only [w, geometricWeight_eq_old] using
      (Homogenization.summable_geometricWeight (s := 1 / 32) (q := 2) (by norm_num))
  have hwOne : ∑' j, w j = 1 := by
    simpa only [w, geometricWeight_eq_old] using
      (Homogenization.tsum_geometricWeight_eq_one (s := 1 / 32) (q := 2) (by norm_num))
  have hprefix : ∑ j ∈ Finset.range N, f j ≤ A := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, w j * A :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
          (hcoarse j (Finset.mem_range.mp hj)) (hw j))
      _ = (∑ j ∈ Finset.range N, w j) * A := by rw [Finset.sum_mul]
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right
        ((hwSum.sum_le_tsum (Finset.range N) fun j _ => hw j).trans_eq hwOne) hA
      _ = _ := one_mul A
  rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q (by norm_num)]
  change (∑' j, f j) ≤ _
  rw [← hf.sum_add_tsum_nat_add N]
  exact add_le_add hprefix (finiteCutoff_fine_defect_sum_le Q F s₀ N)

end SpontaneousStochasticity.Defect
