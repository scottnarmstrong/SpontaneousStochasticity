module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdas
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # The defect on fine descendants of an elliptic cube -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (TriadicCube scalarMatrix)
open Homogenization.Book.Ch02
open CoarseObservables (relativeCoarseEllipticity)
open Algsuperdiff.Section3.Provider.ErrorComparison
  (maxDescendantNormalizedBlockResponseAtScale_scalarMatrix_le_sub_two)

private theorem depthWeight_nonneg {s : ℝ} (hs : 0 ≤ s * 2) (j : ℕ) :
    0 ≤ geometricWeight s 2 j := by
  rw [geometricWeight_eq_old]
  exact Homogenization.geometricWeight_nonneg j hs

/-- The good parent ellipticity controls every geometric depth in the
one-cube defect, with exponent (1/24) in the depth. -/
theorem finiteCutoff_depth_defect_le_ellipticity {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) (j : ℕ) :
    maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (j : ℤ)) F (scalarMatrix s₀) ≤
      (3 : ℝ) ^ ((j : ℝ) / 24) * relativeCoarseEllipticity Q F (1 / 48) s₀ := by
  let k := Q.scale - (j : ℤ)
  let s : ℝ := 1 / 48
  let q : MultiscaleExponent := .finite 1
  have hk : k ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg j)
  have hs : 0 < s := by norm_num [s]
  have hq : q.IsAdmissible := by norm_num [q, MultiscaleExponent.IsAdmissible]
  have hB := (maxDescendant_b_le_maxDescendant_LambdaSq Q F hk hs hq).trans
    (maxDescendant_LambdaSq_le Q F hk hs hq)
  have hS := (maxDescendant_sigmaStarInv_le_maxDescendant_lambdaSq_inv Q F hk hs hq).trans
    (maxDescendant_lambdaSq_inv_le Q F hk hs hq)
  have hD := maxDescendantNormalizedBlockResponseAtScale_scalarMatrix_le_sub_two Q hk F s₀.2
  have hm := add_le_add (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr s₀.2.le))
    (mul_le_mul_of_nonneg_left hS s₀.2.le)
  have he : multiscaleDescendantWeight Q k s = (3 : ℝ) ^ ((j : ℝ) / 24) := by
    unfold multiscaleDescendantWeight
    congr 1
    have hz : Q.scale - k = (j : ℤ) := by dsimp [k]; omega
    rw [hz, Int.cast_natCast]
    dsimp [s]
    ring
  change _ ≤ (3 : ℝ) ^ ((j : ℝ) / 24) *
    ((s₀ : ℝ)⁻¹ * LambdaSq Q s q F + (s₀ : ℝ) * (lambdaSq Q s q F)⁻¹)
  rw [he] at hm
  exact (hD.trans (sub_le_self _ (by norm_num))).trans (hm.trans_eq (by ring))

/-- The fine contribution from depths at least (N) carries the decay
(3^{-N/48}) in the squared composite defect. -/
theorem finiteCutoff_fine_defect_sum_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) (N : ℕ) :
    (∑' j : ℕ, geometricWeight (1 / 32) 2 (j + N) *
      maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - ((j + N : ℕ) : ℤ)) F
        (scalarMatrix s₀)) ≤
      ((1 - (3 : ℝ) ^ (-(1 / 16 : ℝ))) / (1 - (3 : ℝ) ^ (-(1 / 48 : ℝ)))) *
        (3 : ℝ) ^ (-(N : ℝ) / 48) * relativeCoarseEllipticity Q F (1 / 48) s₀ := by
  let Z := relativeCoarseEllipticity Q F (1 / 48) s₀
  let b := (3 : ℝ) ^ (-(1 / 48 : ℝ))
  let C := (1 - (3 : ℝ) ^ (-(1 / 16 : ℝ))) * (3 : ℝ) ^ (-(N : ℝ) / 48) * Z
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hterm (j : ℕ) :
      geometricWeight (1 / 32) 2 (j + N) *
        maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - ((j + N : ℕ) : ℤ)) F
          (scalarMatrix s₀) ≤ C * b ^ j := by
    have h := mul_le_mul_of_nonneg_left (finiteCutoff_depth_defect_le_ellipticity Q F s₀ (j + N))
      (depthWeight_nonneg (s := 1 / 32) (by norm_num) (j + N))
    refine h.trans_eq ?_
    have he (l : ℕ) : geometricWeight (1 / 32) 2 l * (3 : ℝ) ^ ((l : ℝ) / 24) =
        (1 - (3 : ℝ) ^ (-(1 / 16 : ℝ))) * (3 : ℝ) ^ (-(l : ℝ) / 48) := by
      change (1 - (3 : ℝ) ^ (-(1 / 32 : ℝ) * 2)) *
        (3 : ℝ) ^ (-(1 / 32 : ℝ) * 2 * (l : ℝ)) * (3 : ℝ) ^ ((l : ℝ) / 24) = _
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      have hu : -(1 / 32 : ℝ) * 2 * (l : ℝ) + (l : ℝ) / 24 = -(l : ℝ) / 48 := by ring
      rw [hu, show -(1 / 32 : ℝ) * 2 = -(1 / 16 : ℝ) by norm_num]
    rw [← mul_assoc, he, Nat.cast_add]
    have hpow : (3 : ℝ) ^ (-((j : ℝ) + (N : ℝ)) / 48) =
        (3 : ℝ) ^ (-(N : ℝ) / 48) * b ^ j := by
      dsimp [b]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    rw [hpow]
    dsimp only [C, Z]
    ring
  have hsum := (summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale
    Q F (scalarMatrix s₀) (show (0 : ℝ) < 1 / 32 by norm_num)).comp_injective
      (fun _ _ h => Nat.add_right_cancel (m := N) h)
  calc
    _ ≤ ∑' j : ℕ, C * b ^ j :=
      hsum.tsum_le_tsum hterm ((summable_geometric_of_lt_one hb hb1).mul_left C)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hb hb1]
      dsimp only [C, b, Z]
      ring

end SpontaneousStochasticity.Defect
