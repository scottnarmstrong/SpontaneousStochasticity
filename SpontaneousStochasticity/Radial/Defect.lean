module

public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import SpontaneousStochasticity.Tiling.IndexComparison

/-! # The defect at one level below the radial comparison cube -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open scoped ENNReal

private theorem radial_defect_weight_shift (s q : ℝ) (j : ℕ) :
    homogenizationErrorGeometricEWeight s q j =
      ENNReal.ofReal (Real.rpow 3 (s * q)) * homogenizationErrorGeometricEWeight s q (j + 1) := by
  have hpos : (0 : ℝ) < 3 := by norm_num
  have hscale : Real.rpow 3 (s * q) * Real.rpow 3 (-s * q * ((j + 1 : ℕ) : ℝ)) =
      Real.rpow 3 (-s * q * (j : ℝ)) := by
    change (3 : ℝ) ^ (s * q) * (3 : ℝ) ^ (-s * q * ((j + 1 : ℕ) : ℝ)) = _
    rw [← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  unfold homogenizationErrorGeometricEWeight
  rw [mul_left_comm, ← ENNReal.ofReal_mul (show 0 ≤ Real.rpow 3 (s * q) from Real.rpow_nonneg hpos.le _), hscale]

private theorem radial_truncated_defect_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : CoeffOn (cubeDomain Q)) (a₀ : Mat d) (s q : ℝ) (hq : 0 < q) :
    parentTruncatedHomogenizationErrorInfinityFinite Q (Q.scale - 1) (by omega) a a₀ s q ≤
      ENNReal.ofReal (Real.rpow 3 s) *
        parentTruncatedHomogenizationErrorInfinityFinite Q Q.scale le_rfl a a₀ s q := by
  let T (j : ℕ) : ℝ≥0∞ := homogenizationErrorGeometricEWeight s q j *
    (parentMaxNormalizedBlockResponseAtScale Q (Q.scale - (j : ℤ)) (by omega) a a₀) ^ (q / 2)
  let A := ENNReal.ofReal (Real.rpow 3 (s * q))
  have hsum : (∑' j : ℕ, A * T (j + 1)) ≤ A * ∑' j : ℕ, T j := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective T) A
  have hshift (j : ℕ) : homogenizationErrorGeometricEWeight s q j *
      (parentMaxNormalizedBlockResponseAtScale Q (Q.scale - 1 - (j : ℤ))
        (by omega) a a₀) ^ (q / 2) = A * T (j + 1) := by
    rw [radial_defect_weight_shift, mul_assoc]
    have he : Q.scale - 1 - (j : ℤ) = Q.scale - ((j + 1 : ℕ) : ℤ) := by omega
    simp only [T, A, he]
  unfold parentTruncatedHomogenizationErrorInfinityFinite
  simp_rw [hshift]
  refine (ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le)]
  congr 1
  change (ENNReal.ofReal ((3 : ℝ) ^ (s * q))) ^ (1 / q) = ENNReal.ofReal ((3 : ℝ) ^ s)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    (one_div_nonneg.mpr hq.le), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2
  field_simp

/-- The two truncated errors in the forced estimate are controlled by the
same order-1/32 parent defect. The constants record the one-level shift. -/
theorem radial_truncated_defects_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : CoeffOn (cubeDomain Q)) (σ : ℝ) (hσ : 0 < σ) :
    let s₁ : FractionalOrder := ⟨1 / 16, by norm_num, by norm_num⟩
    let s₀ : FractionalOrder := ⟨1 / 32, by norm_num, by norm_num⟩
    let E := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q s₀.1 .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q a) (scalarMatrix σ))
    parentTruncatedHomogenizationErrorInfinityOneScalar Q (Q.scale - 1) (by omega) a σ hσ s₁ ≤
        ENNReal.ofReal (Real.rpow 3 s₁.1) * E ∧
      parentTruncatedHomogenizationErrorInfinityTwoScalar Q (Q.scale - 1) (by omega) a σ hσ s₀ ≤
        ENNReal.ofReal (Real.rpow 3 s₀.1) * E := by
  let s₁ : FractionalOrder := ⟨1 / 16, by norm_num, by norm_num⟩
  let s₀ : FractionalOrder := ⟨1 / 32, by norm_num, by norm_num⟩
  have hs : 2 * s₀.1 = s₁.1 := by
    change 2 * (1 / 32 : ℝ) = 1 / 16
    norm_num
  have htil := (Tiling.tiling_part_ii Q (rootPointwiseCoeffFamily Q a) ⟨σ, hσ⟩ s₀.2.1).2.2.1
  rw [hs] at htil
  have h₁ : parentTruncatedHomogenizationErrorInfinityOneScalar Q (Q.scale - 1) (by omega) a σ hσ s₁ ≤
      ENNReal.ofReal (Real.rpow 3 s₁.1) *
        parentTruncatedHomogenizationErrorInfinityOneScalar Q Q.scale le_rfl a σ hσ s₁ :=
    radial_truncated_defect_le Q a (scalarMatrix σ) s₁.1 1 (by norm_num)
  have h₂ : parentTruncatedHomogenizationErrorInfinityTwoScalar Q (Q.scale - 1) (by omega) a σ hσ s₀ ≤
      ENNReal.ofReal (Real.rpow 3 s₀.1) *
        parentTruncatedHomogenizationErrorInfinityTwoScalar Q Q.scale le_rfl a σ hσ s₀ :=
    radial_truncated_defect_le Q a (scalarMatrix σ) s₀.1 2 (by norm_num)
  rw [parentTruncatedHomogenizationErrorInfinityOneScalar_eq_ofReal Q Q.scale] at h₁
  rw [parentTruncatedHomogenizationErrorInfinityTwoScalar_eq_ofReal Q Q.scale] at h₂
  exact ⟨h₁.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal htil) _), h₂⟩

end SpontaneousStochasticity.Radial
