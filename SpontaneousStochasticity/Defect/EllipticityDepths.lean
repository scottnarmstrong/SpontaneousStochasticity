module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # The depth split in fixed-cutoff coarse ellipticity -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (TriadicCube descendantsAtScale descendantsAtScale_nonempty
  descendantsAtDepth descendantsAtScale_eq_descendantsAtDepth
  exists_descendant_ancestor_at_depth)
open Homogenization.Book.Ch02
open CoarseObservables (relativeCoarseEllipticity)

private theorem depth_set_eq {d : ℕ} (Q : TriadicCube d) (j : ℕ) :
    descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
  rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (Int.natCast_nonneg j))]
  congr 1
  omega

private theorem finiteCutoff_depth_bound {d : ℕ} (Q : TriadicCube d) (n j : ℕ)
    (F L : TriadicCube d → ℝ)
    (hFL : ∀ R, F R ≤ L R)
    (hmono : ∀ {i k : ℤ}, i ≤ k → k ≤ Q.scale →
      finsetSupReal (descendantsAtScale Q k) F ≤ finsetSupReal (descendantsAtScale Q i) F)
    (hdesc : ∀ {W R : TriadicCube d} {k : ℤ}, R ∈ descendantsAtScale W k →
      L R ≤ multiscaleDescendantWeight W k (1 / 64) * L W)
    (hL : ∀ R ∈ descendantsAtDepth Q n, L R ≤ (3 : ℝ) ^ ((n : ℝ) / 96)) :
    finsetSupReal (descendantsAtScale Q (Q.scale - (j : ℤ))) F ≤
      (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32 + (n : ℝ) / 96) := by
  have hj : Q.scale - (j : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg j)
  have hn : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  by_cases hjn : j ≤ n
  · have hnj : Q.scale - (n : ℤ) ≤ Q.scale - (j : ℤ) := by omega
    refine (hmono hnj hj).trans ?_
    apply finsetSupReal_le _ (descendantsAtScale_nonempty Q hn)
    intro R hR
    rw [depth_set_eq] at hR
    simpa [Nat.sub_eq_zero_of_le hjn] using (hFL R).trans (hL R hR)
  · have hnj : n ≤ j := by omega
    apply finsetSupReal_le _ (descendantsAtScale_nonempty Q hj)
    intro R hR
    rw [depth_set_eq, ← Nat.add_sub_of_le hnj] at hR
    obtain ⟨W, hW, hWR⟩ := exists_descendant_ancestor_at_depth n (j - n) hR
    rw [← depth_set_eq] at hWR
    refine (hFL R).trans ((hdesc hWR).trans ?_)
    have hweight : multiscaleDescendantWeight W (W.scale - ((j - n : ℕ) : ℤ)) (1 / 64) =
        (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32) := by
      unfold multiscaleDescendantWeight
      have hscale : W.scale - (W.scale - ((j - n : ℕ) : ℤ)) = ((j - n : ℕ) : ℤ) := by omega
      rw [hscale, Int.cast_natCast]
      congr 1
      ring
    rw [hweight, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (hL W hW) (Real.rpow_nonneg (by norm_num) _)

/-- The cutoff-scale ellipticities control the deep blocks at every depth
with the pointwise exponent. -/
theorem finiteCutoff_depth_blocks_of_cutoff_bounds {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {v : ℝ // 0 < v}) (n j : ℕ)
    (hZ : ∀ R ∈ descendantsAtDepth Q n,
      relativeCoarseEllipticity R a (1 / 64) s₀ ≤ (3 : ℝ) ^ ((n : ℝ) / 96)) :
    (s₀ : ℝ)⁻¹ * maxDescendantBMatrixNormAtScale Q (Q.scale - (j : ℤ)) a ≤
        (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32 + (n : ℝ) / 96) ∧
      (s₀ : ℝ) * maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (j : ℤ)) a ≤
        (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32 + (n : ℝ) / 96) := by
  have hs : (0 : ℝ) < 1 / 64 := by norm_num
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have hs₀ := s₀.2
  have hu₀ := inv_nonneg.mpr hs₀.le
  have hmul {c : ℝ} (hc : 0 ≤ c) (k : ℤ) (F : TriadicCube d → ℝ)
      (hk : k ≤ Q.scale) :
      finsetSupReal (descendantsAtScale Q k) (fun R => c * F R) =
        c * finsetSupReal (descendantsAtScale Q k) F := by
    have hne := descendantsAtScale_nonempty Q hk
    obtain ⟨R, hR, hmax⟩ := Finset.exists_mem_eq_sup' hne F
    have he : finsetSupReal (descendantsAtScale Q k) F = F R :=
      le_antisymm (finsetSupReal_le _ hne (fun W hW => hmax ▸ Finset.le_sup' F hW))
        (le_csSup ((Set.toFinite _).image F).bddAbove ⟨R, hR, rfl⟩)
    apply le_antisymm
    · exact finsetSupReal_le _ hne (fun W hW =>
        mul_le_mul_of_nonneg_left (le_csSup ((Set.toFinite _).image F).bddAbove ⟨W, hW, rfl⟩) hc)
    · rw [he]
      exact le_csSup ((Set.toFinite _).image (fun W => c * F W)).bddAbove ⟨R, hR, rfl⟩
  constructor
  · unfold maxDescendantBMatrixNormAtScale
    rw [← hmul hu₀ (Q.scale - (j : ℤ)) _ (by omega)]
    refine finiteCutoff_depth_bound Q n j (fun R => (s₀ : ℝ)⁻¹ * coarseBMatrixNorm R a)
      (fun R => (s₀ : ℝ)⁻¹ * LambdaSq R (1 / 64) (.finite 1) a)
      (fun R => mul_le_mul_of_nonneg_left (oneCube_b_le_LambdaSq_finite R a hs h1) hu₀)
      (fun {i k} hi hk => ?_) (fun {W R k} h => ?_) (fun R hR => ?_)
    · rw [hmul hu₀ _ _ hk, hmul hu₀ _ _ (hi.trans hk)]
      exact mul_le_mul_of_nonneg_left (maxDescendantBMatrixNormAtScale_le_of_le a Q hi hk) hu₀
    · rw [mul_left_comm (multiscaleDescendantWeight W k _) (s₀ : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_left (descendant_LambdaSq_finite_le a h hs h1) hu₀
    · exact (le_add_of_nonneg_right (mul_nonneg hs₀.le
        (inv_nonneg.mpr (lambdaSq_finite_nonneg R a hs h1)))).trans (hZ R hR)
  · unfold maxDescendantSigmaStarInvMatrixNormAtScale
    rw [← hmul hs₀.le (Q.scale - (j : ℤ)) _ (by omega)]
    refine finiteCutoff_depth_bound Q n j (fun R => (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm R a)
      (fun R => (s₀ : ℝ) * (lambdaSq R (1 / 64) (.finite 1) a)⁻¹)
      (fun R => mul_le_mul_of_nonneg_left (oneCube_sigmaStarInv_le_lambdaSq_finite_inv R a hs h1) hs₀.le)
      (fun {i k} hi hk => ?_) (fun {W R k} h => ?_) (fun R hR => ?_)
    · rw [hmul hs₀.le _ _ hk, hmul hs₀.le _ _ (hi.trans hk)]
      exact mul_le_mul_of_nonneg_left (maxDescendantSigmaStarInvMatrixNormAtScale_le_of_le a Q hi hk) hs₀.le
    · rw [mul_left_comm (multiscaleDescendantWeight W k _) (s₀ : ℝ)]
      exact mul_le_mul_of_nonneg_left (descendant_lambdaSq_finite_inv_le a h hs h1) hs₀.le
    · exact (le_add_of_nonneg_left (mul_nonneg hu₀ (LambdaSq_finite_nonneg R a hs h1))).trans (hZ R hR)

private theorem finiteCutoff_weighted_root_le {n j : ℕ} {u : ℝ} (hu : 0 ≤ u) (hj : n ≤ 2 * j)
    (h : u ≤ (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32 + (n : ℝ) / 96)) :
    geometricWeight (1 / 48) 1 j * u ^ (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (-(j : ℝ) / 192) := by
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hroot := Real.rpow_le_rpow hu h (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← Real.rpow_mul h3.le] at hroot
  have hw : geometricWeight (1 / 48) 1 j ≤ (3 : ℝ) ^ (-(j : ℝ) / 48) := by
    change (1 - (3 : ℝ) ^ (-(1 / 48 : ℝ) * 1)) * (3 : ℝ) ^ (-(1 / 48 : ℝ) * 1 * (j : ℝ)) ≤ _
    rw [show -(1 / 48 : ℝ) * 1 * (j : ℝ) = -(j : ℝ) / 48 by ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg h3.le _) (by
      linarith only [Real.rpow_nonneg h3.le (-(1 / 48 : ℝ) * 1)])
  refine (mul_le_mul hw hroot (Real.rpow_nonneg hu _) (Real.rpow_nonneg h3.le _)).trans ?_
  rw [← Real.rpow_add h3]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
  by_cases hjn : j ≤ n
  · rw [Nat.sub_eq_zero_of_le hjn, Nat.cast_zero]
    have hnj : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hj
    linarith only [hnj, Nat.cast_nonneg (α := ℝ) j]
  · rw [Nat.cast_sub (le_of_not_ge hjn)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem finiteCutoff_root_series_le (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (H : ℕ → ℝ)
    (hH : ∀ j, 0 ≤ H j)
    (hcoarse : ∀ j, 2 * j < n → H j ≤ M)
    (hdeep : ∀ j, n ≤ 2 * j → H j ≤ (3 : ℝ) ^ (((j - n : ℕ) : ℝ) / 32 + (n : ℝ) / 96))
    (hsum : Summable (fun j => geometricWeight (1 / 48) 1 j * H j ^ (1 / 2 : ℝ))) :
    (∑' j, geometricWeight (1 / 48) 1 j * H j ^ (1 / 2 : ℝ)) ≤
      M ^ (1 / 2 : ℝ) + (1 - (3 : ℝ) ^ (-(1 / 192 : ℝ)))⁻¹ := by
  let w (j : ℕ) := geometricWeight (1 / 48) 1 j
  let b := (3 : ℝ) ^ (-(1 / 192 : ℝ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hw (j : ℕ) : 0 ≤ w j := by
    change 0 ≤ geometricWeight (1 / 48) 1 j
    rw [geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg j (by norm_num)
  have hwSum : Summable (fun j => w j) := by
    simpa only [w, geometricWeight_eq_old] using Homogenization.summable_geometricWeight
      (s := 1 / 48) (q := 1) (by norm_num)
  have hwOne : ∑' j, w j = 1 := by
    simpa only [w, geometricWeight_eq_old] using Homogenization.tsum_geometricWeight_eq_one
      (s := 1 / 48) (q := 1) (by norm_num)
  have hbSum := summable_geometric_of_lt_one hb hb1
  have hterm (j : ℕ) : w j * H j ^ (1 / 2 : ℝ) ≤ w j * M ^ (1 / 2 : ℝ) + b ^ j := by
    by_cases hj : 2 * j < n
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH j) (hcoarse j hj)
        (by norm_num)) (hw j)).trans (le_add_of_nonneg_right (pow_nonneg hb _))
    · have h := finiteCutoff_weighted_root_le (hH j) (le_of_not_gt hj) (hdeep j (le_of_not_gt hj))
      have he : b ^ j = (3 : ℝ) ^ (-(j : ℝ) / 192) := by
        dsimp only [b]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        ring
      rw [← he] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (hw j) (Real.rpow_nonneg hM _)))
  calc
    _ ≤ (∑' (j : ℕ), (w j * M ^ (1 / 2 : ℝ) + b ^ j)) :=
      hsum.tsum_le_tsum hterm ((hwSum.mul_right _).add hbSum)
    _ = _ := by
      rw [Summable.tsum_add (hwSum.mul_right _) hbSum, tsum_mul_right, hwOne, one_mul,
        tsum_geometric_of_lt_one hb hb1]

/-- The good cutoff tiles and the coarse block bounds imply the uniform
(Z_{1/48}) bound with the two coarse/fine contributions separated. -/
theorem finiteCutoff_ellipticity_of_depth_split {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {v : ℝ // 0 < v}) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ R ∈ descendantsAtDepth Q n,
      relativeCoarseEllipticity R a (1 / 64) s₀ ≤ (3 : ℝ) ^ ((n : ℝ) / 96))
    (hcoarse : ∀ j, 2 * j < n →
      (s₀ : ℝ)⁻¹ * maxDescendantBMatrixNormAtScale Q (Q.scale - (j : ℤ)) a ≤ M ∧
      (s₀ : ℝ) * maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (j : ℤ)) a ≤ M) :
    relativeCoarseEllipticity Q a (1 / 48) s₀ ≤
      2 * (M ^ (1 / 2 : ℝ) + (1 - (3 : ℝ) ^ (-(1 / 192 : ℝ)))⁻¹) ^ 2 := by
  let s : ℝ := 1 / 48
  let V := M ^ (1 / 2 : ℝ) + (1 - (3 : ℝ) ^ (-(1 / 192 : ℝ)))⁻¹
  have hs : 0 < s := by norm_num [s]
  have hs' : 0 ≤ s * 1 := by positivity
  have hj (j : ℕ) : Q.scale - (j : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg j)
  let U (j : ℕ) := maxDescendantBMatrixNormAtScale Q (Q.scale - (j : ℤ)) a
  let L (j : ℕ) := maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (j : ℤ)) a
  have hU (j : ℕ) : 0 ≤ U j := maxDescendantBMatrixNormAtScale_nonneg Q (hj j) a
  have hL (j : ℕ) : 0 ≤ L j := maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (hj j) a
  have scaled {c : ℝ} (hc : 0 ≤ c) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j)
      (hSum : Summable (fun j => geometricWeight s 1 j * F j ^ (1 / 2 : ℝ))) :
      Summable (fun j => geometricWeight s 1 j * (c * F j) ^ (1 / 2 : ℝ)) ∧
      (∑' j, geometricWeight s 1 j * (c * F j) ^ (1 / 2 : ℝ)) =
        c ^ (1 / 2 : ℝ) * (∑' j, geometricWeight s 1 j * F j ^ (1 / 2 : ℝ)) := by
    have he (j : ℕ) : geometricWeight s 1 j * (c * F j) ^ (1 / 2 : ℝ) =
        c ^ (1 / 2 : ℝ) * (geometricWeight s 1 j * F j ^ (1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hc (hF j), mul_left_comm]
    simp_rw [he]
    exact ⟨hSum.mul_left _, tsum_mul_left⟩
  have hu' := LambdaSqFinite_rpow_q_div_two_eq_tsum Q s 1 a zero_lt_one hs'
  have hl' := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q s 1 a zero_lt_one hs'
  have hUs := scaled (inv_nonneg.mpr s₀.2.le) U hU
    (summable_B_series_pointwiseCoeffField Q a hs zero_lt_one)
  have hLs := scaled s₀.2.le L hL (summable_sigmaStarInv_series_pointwiseCoeffField Q a hs zero_lt_one)
  have hu := finiteCutoff_root_series_le n hM _ (fun j => mul_nonneg (inv_nonneg.mpr s₀.2.le) (hU j))
    (fun j h => (hcoarse j h).1) (fun j _ => (finiteCutoff_depth_blocks_of_cutoff_bounds Q a s₀ n j hZ).1)
    hUs.1
  have hl := finiteCutoff_root_series_le n hM _ (fun j => mul_nonneg s₀.2.le (hL j))
    (fun j h => (hcoarse j h).2) (fun j _ => (finiteCutoff_depth_blocks_of_cutoff_bounds Q a s₀ n j hZ).2)
    hLs.1
  rw [hUs.2] at hu
  rw [hLs.2] at hl
  dsimp only [U] at hu
  dsimp only [L] at hl
  have heu : Real.rpow (LambdaSq Q s (.finite 1) a) (1 / 2) =
      ∑' j, geometricWeight s 1 j * U j ^ (1 / 2 : ℝ) := hu'
  have hel : Real.rpow (lambdaSq Q s (.finite 1) a) (-1 / 2) =
      ∑' j, geometricWeight s 1 j * L j ^ (1 / 2 : ℝ) := hl'
  rw [← heu] at hu
  rw [← hel] at hl
  have huV : (s₀ : ℝ)⁻¹ ^ (1 / 2 : ℝ) * Real.rpow (LambdaSq Q s (.finite 1) a) (1 / 2) ≤ V := hu
  have hlV : (s₀ : ℝ) ^ (1 / 2 : ℝ) * Real.rpow (lambdaSq Q s (.finite 1) a) (-1 / 2) ≤ V := hl
  have hUp := LambdaSq_finite_nonneg Q a hs le_rfl
  have hLp := lambdaSq_finite_nonneg Q a hs le_rfl
  have hUsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr s₀.2.le) _)
    (Real.rpow_nonneg hUp _)) huV 2
  have hLsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg s₀.2.le _)
    (Real.rpow_nonneg hLp _)) hlV 2
  have hsql : (Real.rpow (lambdaSq Q s (.finite 1) a) (-1 / 2)) ^ 2 =
      (lambdaSq Q s (.finite 1) a)⁻¹ := by
    rw [← Real.rpow_two (Real.rpow (lambdaSq Q s (.finite 1) a) (-1 / 2))]
    exact (Real.rpow_mul hLp (-1 / 2) 2).symm.trans
      (by rw [show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one])
  have hsquare {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x :=
    Homogenization.sq_rpow_half_eq_self_of_nonneg hx
  have hsql' : (lambdaSq Q s (.finite 1) a ^ (-1 / 2 : ℝ)) ^ 2 =
      (lambdaSq Q s (.finite 1) a)⁻¹ := hsql
  rw [mul_pow, hsquare (inv_nonneg.mpr s₀.2.le), hsquare hUp] at hUsq
  rw [mul_pow, hsquare s₀.2.le, hsql'] at hLsq
  change relativeCoarseEllipticity Q a s s₀ ≤ 2 * V ^ 2
  simpa only [relativeCoarseEllipticity, two_mul] using add_le_add hUsq hLsq

end SpontaneousStochasticity.Defect
