module

public import Homogenization.Book.Ch02.HomogenizationError
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite

/-! # Tiling a defect estimate across three scales -/

public section

namespace SpontaneousStochasticity.DefectTail

open Homogenization (Mat TriadicCube descendantsAtDepth descendantsAtScale
  descendantsAtDepth_card descendantsAtDepth_nonempty
  exists_descendant_ancestor_at_depth descendantsAtScale_eq_descendantsAtDepth
  descendantsAtScale_nonempty descendant_scale_eq_of_mem_descendantsAtScale)
open Homogenization.Book.Ch02
open scoped BigOperators

private theorem depthWeight_antitone {s : ℝ} (hs : 0 < s) :
    Antitone (geometricWeight s 2) := by
  intro i j hij
  rw [geometricWeight_eq_old, geometricWeight_eq_old]
  unfold Homogenization.geometricWeight
  have hbase : 0 ≤ 1 - (3 : ℝ) ^ (-s * 2) := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 3)
      (by linarith : -s * 2 ≤ 0)
    linarith
  apply mul_le_mul_of_nonneg_left _ hbase
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast hij) (by linarith)

/-- If all depth-three tiles have squared defect at most `B`, the parent
has squared defect at most `(3^(3d)+3) B`. The finite prefix uses
subadditivity of the response, and the remaining levels are charged to the tiles. -/
theorem cutoff_defect_sq_le_of_depth_three_tiles {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (a₀ : Mat d) {s B : ℝ}
    (hs : 0 < s)
    (hB : ∀ R ∈ descendantsAtDepth Q 3,
      (HomogenizationErrorOnCube R s .infinity (.finite 2) a a₀) ^ 2 ≤ B) :
    (HomogenizationErrorOnCube Q s .infinity (.finite 2) a a₀) ^ 2 ≤
      ((3 : ℝ) ^ (3 * d) + 3) * B := by
  classical
  let D := descendantsAtDepth Q 3
  let k := Q.scale - 3
  let F := fun (R : TriadicCube d) (n : ℕ) =>
    geometricWeight s 2 n *
      maxDescendantNormalizedBlockResponseAtScale R (R.scale - (n : ℤ)) a a₀
  have hs2 : 0 ≤ s * 2 := by positivity
  have hw (n : ℕ) : 0 ≤ geometricWeight s 2 n := by
    rw [geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg n hs2
  have hnon (R : TriadicCube d) (n : ℕ) : 0 ≤ F R n :=
    mul_nonneg (hw n) (maxDescendantNormalizedBlockResponseAtScale_nonneg R (by omega) a a₀)
  have hsum (R : TriadicCube d) : Summable (F R) :=
    summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale R a a₀ hs
  have hEq (R : TriadicCube d) :
      (HomogenizationErrorOnCube R s .infinity (.finite 2) a a₀) ^ 2 = ∑' n, F R n := by
    rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum R hs a a₀]
  have hDs : descendantsAtScale Q k = D := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by dsimp [k]; omega)]
    simp [k, D]
  have htail (n : ℕ) : F Q (3 + n) ≤ ∑ R ∈ D, F R n := by
    let l := Q.scale - ((3 + n : ℕ) : ℤ)
    have hl : l ≤ Q.scale := by dsimp [l]; omega
    obtain ⟨S, hS⟩ := descendantsAtScale_nonempty Q hl
    have hD : maxDescendantNormalizedBlockResponseAtScale Q l a a₀ ≤
        ∑ R ∈ D, maxDescendantNormalizedBlockResponseAtScale R (R.scale - (n : ℤ)) a a₀ := by
      unfold maxDescendantNormalizedBlockResponseAtScale at ⊢
      apply finsetSupReal_le _ ⟨S, hS⟩
      intro T hT
      have hT' : T ∈ descendantsAtDepth Q (3 + n) := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q hl] at hT
        rwa [show (Q.scale - l).toNat = 3 + n by dsimp [l]; omega] at hT
      obtain ⟨R, hR, hTR⟩ := exists_descendant_ancestor_at_depth 3 n hT'
      have hTR' : T ∈ descendantsAtScale R (R.scale - (n : ℤ)) := by
        rw [descendantsAtScale_eq_descendantsAtDepth R (by omega)]
        rwa [show (R.scale - (R.scale - (n : ℤ))).toNat = n by omega]
      exact (normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale
        a a₀ hTR').trans (Finset.single_le_sum
          (fun U _ => maxDescendantNormalizedBlockResponseAtScale_nonneg U (k := U.scale - (n : ℤ))
            (by omega) a a₀) hR)
    have hnn := maxDescendantNormalizedBlockResponseAtScale_nonneg Q hl a a₀
    calc
      _ ≤ geometricWeight s 2 n * maxDescendantNormalizedBlockResponseAtScale Q l a a₀ :=
        mul_le_mul_of_nonneg_right (depthWeight_antitone hs (Nat.le_add_left n 3)) hnn
      _ ≤ _ := by
        simpa only [F, Finset.mul_sum] using mul_le_mul_of_nonneg_left hD (hw n)
  have htop (n : ℕ) (hn : n ∈ Finset.range 3) : F Q n ≤ B := by
    let l := Q.scale - (n : ℤ)
    have hl : l ≤ Q.scale := by dsimp [l]; omega
    have hkl : k ≤ l := by
      have := Finset.mem_range.mp hn
      dsimp [k, l]
      omega
    have hc : maxDescendantNormalizedBlockResponseAtScale Q l a a₀ ≤
        maxDescendantNormalizedBlockResponseAtScale Q k a a₀ := by
      unfold maxDescendantNormalizedBlockResponseAtScale
      apply finsetSupReal_le _ (descendantsAtScale_nonempty Q hl)
      intro R hR
      have hRscale := descendant_scale_eq_of_mem_descendantsAtScale hR
      have hkR : k ≤ R.scale := by omega
      exact (normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale_of_le
        R hkR a a₀).trans (maxDescendantNormalizedBlockResponseAtScale_le_of_mem_descendantsAtScale
          a a₀ hR hkR)
    have hw0 : geometricWeight s 2 n ≤ geometricWeight s 2 0 :=
      depthWeight_antitone hs (Nat.zero_le n)
    have hmax : maxDescendantNormalizedBlockResponseAtScale Q k a a₀ =
        finsetSupReal D (fun R => normalizedBlockResponseMax R a a₀) := by
      unfold maxDescendantNormalizedBlockResponseAtScale
      rw [hDs]
    have hmaxB : geometricWeight s 2 0 *
        maxDescendantNormalizedBlockResponseAtScale Q k a a₀ ≤ B := by
      obtain ⟨R, hR, hRmax⟩ := Finset.exists_max_image D (fun R => normalizedBlockResponseMax R a a₀)
        (descendantsAtDepth_nonempty Q 3)
      rw [hmax]
      refine (mul_le_mul_of_nonneg_left
        (finsetSupReal_le D (descendantsAtDepth_nonempty Q 3) hRmax) (hw 0)).trans ?_
      have hzero : F R 0 = geometricWeight s 2 0 * normalizedBlockResponseMax R a a₀ := by
        simp [F, maxDescendantNormalizedBlockResponseAtScale, finsetSupReal]
      rw [← hzero]
      exact ((hsum R).le_tsum 0 fun n _ => hnon R n).trans ((hEq R).symm.trans_le (hB R hR))
    calc
      _ ≤ geometricWeight s 2 n * maxDescendantNormalizedBlockResponseAtScale Q k a a₀ :=
        mul_le_mul_of_nonneg_left hc (hw n)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hw0
        (maxDescendantNormalizedBlockResponseAtScale_nonneg Q (by dsimp [k]; omega) a a₀)).trans hmaxB
  have hcount : D.card = 3 ^ (3 * d) := by rw [descendantsAtDepth_card, ← pow_mul, Nat.mul_comm]
  have htailSum : (∑' n : ℕ, F Q (3 + n)) ≤ ∑ R ∈ D, ∑' n : ℕ, F R n := by
    rw [← Summable.tsum_finsetSum (fun R _ => hsum R)]
    refine ((hsum Q).comp_injective (fun i j h => Nat.add_left_cancel h)).tsum_le_tsum htail ?_
    have hfin (tiles : Finset (TriadicCube d)) : Summable (fun n => ∑ R ∈ tiles, F R n) := by
      induction tiles using Finset.induction_on with
      | empty => simp
      | insert R tiles hR ih =>
        simpa only [Finset.sum_insert hR] using (hsum R).add ih
    exact hfin D
  rw [hEq, ← (hsum Q).sum_add_tsum_nat_add 3]
  simp_rw [Nat.add_comm _ 3]
  calc
    _ ≤ (∑ _n ∈ Finset.range 3, B) + ∑ R ∈ D, ∑' n : ℕ, F R n :=
      add_le_add (Finset.sum_le_sum htop) htailSum
    _ ≤ (∑ _n ∈ Finset.range 3, B) + ∑ _R ∈ D, B :=
      add_le_add_right (Finset.sum_le_sum (s := D) fun R hR =>
        (hEq R).symm.trans_le (hB R hR)) _
    _ = _ := by simp [hcount]; ring

end SpontaneousStochasticity.DefectTail
