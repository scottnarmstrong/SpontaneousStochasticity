module

public import SpontaneousStochasticity.CoarseObservables.CubeCoefficients
public import Homogenization.Book.Ch02.HomogenizationError
import SpontaneousStochasticity.CoarseObservables.ResponseContinuity
import SpontaneousStochasticity.CoarseObservables.DepthContinuity

/-! # L-infinity continuity of the multiscale defect -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat TriadicCube openCubeSet descendantsAtScale descendantsAtScale_nonempty
  openCubeSet_subset_of_mem_descendantsAtScale blockMatrixOfCoeffNormSqBound
  fullBlockMatRowAbsSqBound)
open Homogenization.Book.Ch02

variable {d : ℕ} [NeZero d]

private theorem continuous_cutoff_scaleResponse (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) (a₀ : Mat d) (p : MultiscaleExponent)
    (hp : p.IsAdmissible) (n : ℕ) :
    Continuous (fun k : CutoffSkewBall Q K =>
      scaleResponseAtScale Q (Q.scale - (n : ℤ)) p (cutoffLinfTriadicFamily Q nu K k) a₀) := by
  let a := cutoffLinfTriadicFamily Q nu K
  let D := descendantsAtScale Q (Q.scale - (n : ℤ))
  have hk : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (by exact_mod_cast Nat.zero_le n)
  have he (R : TriadicCube d) (hR : R ∈ D) :
      Continuous (fun k => normalizedBlockResponseMax R (a k) a₀) := by
    rw [← continuousOn_univ]
    exact continuousOn_cutoff_normalized_response_of_matrix R a₀ a
      (continuous_cutoffLinfTriadicFamily_matrix Q R
        (openCubeSet_subset_of_mem_descendantsAtScale hk hR) nu K).continuousOn
  cases p with
  | finite p =>
    have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
    unfold scaleResponseAtScale finsetAverageReal
    exact (continuous_const.mul (continuous_finsetSum D (fun R hR =>
      (he R hR).rpow_const (fun _ => Or.inr (by positivity))))).rpow_const
        (fun _ => Or.inr (by positivity))
  | infinity =>
    exact (continuous_cutoff_finsetSupReal D (descendantsAtScale_nonempty Q hk) _ he).rpow_const
      (fun _ => Or.inr (by norm_num))

private theorem cutoff_scaleResponse_bounds (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (a₀ : Mat d) (p : MultiscaleExponent) (hp : p.IsAdmissible) {l : ℤ} (hl : l ≤ Q.scale) :
    let C := normalizedBlockResponseUniformBound Q a a₀
    0 ≤ scaleResponseAtScale Q l p a a₀ ∧ scaleResponseAtScale Q l p a a₀ ≤ Real.rpow C (1 / 2) := by
  intro C
  cases p with
  | infinity =>
    exact ⟨scaleResponseAtScale_infinity_nonneg Q hl a a₀,
      scaleResponseAtScale_infinity_le_uniform Q hl a a₀⟩
  | finite p =>
    have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
    let D := descendantsAtScale Q l
    have hD : 0 < (D.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (descendantsAtScale_nonempty Q hl)
    let H := fun R => Real.rpow (normalizedBlockResponseMax R a a₀) (p / 2)
    have hH (R : TriadicCube d) (hR : R ∈ D) : 0 ≤ H R ∧ H R ≤ Real.rpow C (p / 2) := by
      have hh := normalizedBlockResponseMax_nonneg R a a₀
      exact ⟨Real.rpow_nonneg hh _, Real.rpow_le_rpow hh
        ((normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a a₀ hR).trans
          (maxDescendantNormalizedBlockResponseAtScale_le_uniform Q hl a a₀)) (by positivity)⟩
    obtain ⟨R, hR⟩ := descendantsAtScale_nonempty Q hl
    have hC : 0 ≤ C := (normalizedBlockResponseMax_nonneg R a a₀).trans
      ((normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a a₀ hR).trans
        (maxDescendantNormalizedBlockResponseAtScale_le_uniform Q hl a a₀))
    let avg := (D.card : ℝ)⁻¹ * ∑ i ∈ D, H i
    have hAvg : 0 ≤ avg :=
      mul_nonneg (inv_nonneg.mpr hD.le) (Finset.sum_nonneg fun i hi => (hH i hi).1)
    have hUpper : avg ≤ Real.rpow C (p / 2) := by
      calc
        _ ≤ (D.card : ℝ)⁻¹ * ∑ _i ∈ D, Real.rpow C (p / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (hH i hi).2) (inv_nonneg.mpr hD.le)
        _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
    change 0 ≤ Real.rpow avg (1 / p) ∧ Real.rpow avg (1 / p) ≤ _
    refine ⟨Real.rpow_nonneg hAvg _, (Real.rpow_le_rpow hAvg hUpper (by positivity)).trans_eq ?_⟩
    change (C ^ (p / 2)) ^ (1 / p) = C ^ (1 / 2 : ℝ)
    rw [← Real.rpow_mul hC]
    have he : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
    rw [he]

/-- The defect is continuous on each bounded ball of skew L-infinity fields,
including both endpoint exponents. -/
theorem continuous_cutoffLinf_defect (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) {s : ℝ} (hs : 0 < s) (a₀ : Mat d)
    (p q : MultiscaleExponent) (hp : p.IsAdmissible) (hq : q.IsAdmissible) :
    Continuous (fun k : CutoffSkewBall Q K =>
      HomogenizationErrorOnCube Q s p q (cutoffLinfTriadicFamily Q nu K k) a₀) := by
  let a := cutoffLinfTriadicFamily Q nu K
  let Lam := ((d : ℝ) * (d : ℝ) * ((nu : ℝ) + K) ^ 2 + (nu : ℝ) ^ 2) / (nu : ℝ)
  let c := ((nu : ℝ) / (1 + 2 * Lam ^ 2))⁻¹
  let C := c * fullBlockMatRowAbsSqBound (constantFullBlockMatrixSqrt a₀) +
    c * blockMatrixOfCoeffNormSqBound (nu : ℝ) Lam *
      fullBlockMatRowAbsSqBound (constantFullBlockMatrixInvSqrt a₀)
  let H := fun (n : ℕ) k => scaleResponseAtScale Q (Q.scale - (n : ℤ)) p (a k) a₀
  let B := Real.rpow (max 0 C) (1 / 2 : ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg (le_max_left 0 C) _
  have hb (n : ℕ) (k : CutoffSkewBall Q K) : 0 ≤ H n k ∧ H n k ≤ B := by
    have h := cutoff_scaleResponse_bounds Q (a k) a₀ p hp
      (sub_le_self Q.scale (show 0 ≤ (n : ℤ) by exact_mod_cast Nat.zero_le n))
    have hC : 0 ≤ C := by
      have hzero := maxDescendantNormalizedBlockResponseAtScale_nonneg Q le_rfl (a k) a₀
      exact hzero.trans (maxDescendantNormalizedBlockResponseAtScale_le_uniform Q le_rfl (a k) a₀)
    rw [show B = Real.rpow C (1 / 2 : ℝ) by dsimp [B]; rw [max_eq_right hC]]
    exact h
  have hc : ∀ n, Continuous (H n) := continuous_cutoff_scaleResponse Q nu K a₀ p hp
  cases q with
  | finite q =>
    have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
    exact (continuous_cutoff_depth_sum s q (mul_pos hs hq') q hq'.le H hc hb).rpow_const
      (fun _ => Or.inr (by positivity))
  | infinity =>
    refine (continuous_cutoff_depth_sup s hs H hc hB hb).congr ?_
    intro k
    unfold HomogenizationErrorOnCube HomogenizationError HomogenizationErrorInfinity
    change sSup (Set.range fun n : ℕ => Real.rpow 3 (-s * (n : ℝ)) * H n k) = _
    apply congrArg sSup
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm, H, a]

end SpontaneousStochasticity.CoarseObservables
