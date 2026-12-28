module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.Book.Ch02.Theorems.HomogenizationError.InfinityOne
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # The common probability weights for the two scale exponents -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube scalarMatrix)
open Homogenization.Book.Ch02

private theorem tiling_weight_eq (u : ℝ) (n : ℕ) :
    geometricWeight (2 * u) 1 n = geometricWeight u 2 n := by
  calc
    _ = Homogenization.geometricWeight u 2 n := by
      rw [geometricWeight_eq_old, Homogenization.geometricWeight_eq_mul_one u 2,
        mul_comm u 2]
    _ = _ := (geometricWeight_eq_old u 2 n).symm

private theorem tiling_weighted_mean_sq_le {w f : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hwSum : Summable w) (hwOne : ∑' n, w n = 1)
    (hfSum : Summable (fun n => w n * f n))
    (hfSqSum : Summable (fun n => w n * f n ^ 2)) :
    (∑' n, w n * f n) ^ 2 ≤ ∑' n, w n * f n ^ 2 := by
  let m := ∑' n, w n * f n
  have he (n : ℕ) :
      w n * (f n - m) ^ 2 =
        w n * f n ^ 2 - (w n * f n) * (2 * m) + w n * m ^ 2 := by ring
  have hvar : 0 ≤ ∑' n, w n * (f n - m) ^ 2 :=
    tsum_nonneg fun n => mul_nonneg (hw n) (sq_nonneg _)
  simp_rw [he] at hvar
  rw [Summable.tsum_add (hfSqSum.sub (hfSum.mul_right _)) (hwSum.mul_right _),
    Summable.tsum_sub hfSqSum (hfSum.mul_right _), tsum_mul_right, tsum_mul_right,
    hwOne, one_mul] at hvar
  change 0 ≤ (∑' n, w n * f n ^ 2) - m * (2 * m) + m ^ 2 at hvar
  linarith only [hvar, show m * (2 * m) = 2 * m ^ 2 by ring]

private theorem tiling_lambdaUpper_change {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {u : ℝ} (hu : 0 < u) :
    LambdaSq Q (2 * u) (.finite 1) a ≤ LambdaSq Q u (.finite 2) a := by
  have h := LambdaSq_finite_one_le_tsum_weighted_maxDescendantBMatrixNormAtScale
    Q a (s := 2 * u) (by positivity)
  simp_rw [tiling_weight_eq] at h
  have he := LambdaSqFinite_rpow_q_div_two_eq_tsum Q u 2 a (by norm_num) (by positivity)
  norm_num at he
  exact h.trans_eq (by simpa only [LambdaSq_finite, Real.rpow_one] using he.symm)

private theorem tiling_lambdaLower_change {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {u : ℝ} (hu : 0 < u) :
    (lambdaSq Q (2 * u) (.finite 1) a)⁻¹ ≤ (lambdaSq Q u (.finite 2) a)⁻¹ := by
  have h := lambdaSq_finite_one_inv_le_tsum_weighted_maxDescendantSigmaStarInvMatrixNormAtScale
    Q a (s := 2 * u) (by positivity)
  simp_rw [tiling_weight_eq] at h
  have he := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q u 2 a (by norm_num) (by positivity)
  norm_num at he
  exact h.trans_eq (by simpa only [lambdaSq_finite, Real.rpow_one, Real.rpow_neg_one] using he.symm)

private theorem tiling_defect_change {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {u : ℝ} (hu : 0 < u) :
    HomogenizationErrorOnCube Q (2 * u) .infinity (.finite 1) a (scalarMatrix s₀) ≤
      HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix s₀) := by
  let a₀ := scalarMatrix (s₀ : ℝ) (d := d)
  let f := fun n : ℕ => scaleResponseAtScale Q (Q.scale - (n : ℤ)) .infinity a a₀
  let w := geometricWeight u 2
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hu2 : 0 < u * (2 : ℝ) := by positivity
  have hw (n : ℕ) : 0 ≤ w n := Homogenization.geometricWeight_nonneg n hu2.le
  have hwSum : Summable w := Homogenization.summable_geometricWeight hu2
  have hwOne : ∑' n, w n = 1 := Homogenization.tsum_geometricWeight_eq_one hu2
  have hfSum : Summable (fun n => w n * f n) := by
    simpa only [w, f, tiling_weight_eq] using
      summable_homogenizationErrorOnCube_infinity_one_terms Q a a₀
        (s := 2 * u) (by positivity)
  have hfSq (n : ℕ) :
      f n ^ 2 = maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a a₀ :=
    scaleResponseAtScale_infinity_sq_eq Q (hk n) a a₀
  have hfSqSum : Summable (fun n => w n * f n ^ 2) := by
    simp_rw [hfSq]
    exact Homogenization.summable_geometricWeight_mul_of_nonneg_of_le hu2
      (fun n => maxDescendantNormalizedBlockResponseAtScale_nonneg Q (hk n) a a₀)
      (fun n => maxDescendantNormalizedBlockResponseAtScale_le_uniform Q (hk n) a a₀)
  have h := tiling_weighted_mean_sq_le hw hwSum hwOne hfSum hfSqSum
  change HomogenizationErrorOnCube Q (2 * u) .infinity (.finite 1) a a₀ ≤
    HomogenizationErrorOnCube Q u .infinity (.finite 2) a a₀
  have hnonneg : 0 ≤ HomogenizationErrorOnCube Q u .infinity (.finite 2) a a₀ := by
    change 0 ≤ Real.rpow _ _
    exact Real.rpow_nonneg
      (tsum_nonneg fun n => mul_nonneg (hw n)
        (Real.rpow_nonneg (scaleResponseAtScale_infinity_nonneg Q (hk n) a a₀) _)) _
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hnonneg
  rw [homogenizationErrorOnCube_infinity_one_eq_tsum,
    homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hu]
  simp_rw [tiling_weight_eq]
  simpa only [w, f, hfSq] using h

/-- Lemma 4.6(ii), the three changes from scale exponent two to one. The depth weights stay fixed
because the product of the two indices stays fixed. -/
theorem tiling_index_weights {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {u : ℝ} (hu : 0 < u) :
    LambdaSq Q (2 * u) (.finite 1) a ≤ LambdaSq Q u (.finite 2) a ∧
    (lambdaSq Q (2 * u) (.finite 1) a)⁻¹ ≤ (lambdaSq Q u (.finite 2) a)⁻¹ ∧
    HomogenizationErrorOnCube Q (2 * u) .infinity (.finite 1) a (scalarMatrix s₀) ≤
      HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix s₀) :=
  ⟨tiling_lambdaUpper_change Q a hu, tiling_lambdaLower_change Q a hu,
    tiling_defect_change Q a s₀ hu⟩

end SpontaneousStochasticity.Tiling
