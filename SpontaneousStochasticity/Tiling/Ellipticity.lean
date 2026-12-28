module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.SmallTail
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Tiling estimates for the upper and inverse lower ellipticity -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube descendantsAtScale descendantsAtScale_nonempty
  descendantsAtDepth descendantsAtScale_eq_descendantsAtDepth
  descendant_scale_eq_of_mem_descendantsAtScale)
open Homogenization.Book.Ch02
open SpontaneousStochasticity.CoarseObservables (relativeCoarseEllipticity)

private theorem tiling_depth_eq {d : ℕ} (Q : TriadicCube d) (n : ℕ) :
    descendantsAtScale Q (Q.scale - (n : ℤ)) = descendantsAtDepth Q n := by
  rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (Int.natCast_nonneg n))]
  congr 1
  omega

private theorem tiling_depth_bound {d : ℕ} (Q : TriadicCube d) (k : ℕ)
    (F L : TriadicCube d → ℝ) (s' : ℝ) (hs' : 0 < s')
    (hF : ∀ R, 0 ≤ F R) (hFL : ∀ R, F R ≤ L R)
    (hmono : ∀ {l m : ℤ}, l ≤ m → m ≤ Q.scale →
      finsetSupReal (descendantsAtScale Q m) F ≤ finsetSupReal (descendantsAtScale Q l) F)
    (hdesc : ∀ {W R : TriadicCube d} {l : ℤ}, R ∈ descendantsAtScale W l →
      L R ≤ multiscaleDescendantWeight W l s' * L W)
    (n : ℕ) :
    finsetSupReal (descendantsAtScale Q (Q.scale - (n : ℤ))) F ≤
      Real.rpow 3 (2 * s' * (n : ℝ)) *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ))) L := by
  let T := descendantsAtScale Q (Q.scale - (k : ℤ))
  have hT : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg k))
  have hL : ∀ W ∈ T, L W ≤ finsetSupReal T L := by
    intro W hW
    unfold finsetSupReal
    exact le_csSup ((Set.toFinite _).image L).bddAbove ⟨W, hW, rfl⟩
  have hM : 0 ≤ finsetSupReal T L :=
    finsetSupReal_nonneg T L (fun R _ => (hF R).trans (hFL R))
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hpow : 1 ≤ Real.rpow 3 (2 * s' * (n : ℝ)) :=
    Real.one_le_rpow h3 (by positivity)
  have hnQ : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  by_cases hn : n ≤ k
  · have hkn : Q.scale - (k : ℤ) ≤ Q.scale - (n : ℤ) := by omega
    exact (hmono hkn hnQ).trans ((finsetSupReal_mono T hT (fun R _ => hFL R)).trans
      (le_mul_of_one_le_left hM hpow))
  · have hnk : k ≤ n := by omega
    refine finsetSupReal_le _ (descendantsAtScale_nonempty Q hnQ) ?_
    intro R hR
    rw [tiling_depth_eq, ← Nat.add_sub_of_le hnk] at hR
    obtain ⟨W, hW, hRW⟩ := smallTail_exists_descendant_ancestor_at_depth k (n - k) hR
    rw [← tiling_depth_eq] at hW hRW
    have hWle : W.scale - (↑(n - k) : ℤ) ≤ W.scale :=
      sub_le_self _ (Int.natCast_nonneg _)
    have hweight : multiscaleDescendantWeight W (W.scale - (↑(n - k) : ℤ)) s' =
        Real.rpow 3 (2 * s' * ((n - k : ℕ) : ℝ)) := by
      rw [← old_descendantWeight_eq_multiscaleDescendantWeight W hWle]
      have he : (W.scale - (W.scale - (↑(n - k) : ℤ))).toNat = n - k := by omega
      rw [he]
    rw [show ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) from Nat.cast_sub hnk] at hweight
    have hpow' : Real.rpow 3 (2 * s' * ((n : ℝ) - (k : ℝ))) ≤
        Real.rpow 3 (2 * s' * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h3
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg k)) (by positivity))
    calc
      F R ≤ L R := hFL R
      _ ≤ Real.rpow 3 (2 * s' * ((n : ℝ) - (k : ℝ))) * L W := by
        simpa only [hweight] using hdesc hRW
      _ ≤ Real.rpow 3 (2 * s' * ((n : ℝ) - (k : ℝ))) * finsetSupReal T L :=
        mul_le_mul_of_nonneg_left (hL W hW) (Real.rpow_nonneg (by norm_num) _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow' hM

private noncomputable def tiling_factor (s s' : ℝ) : ℝ :=
  Homogenization.geometricDiscount s 1 / Homogenization.geometricDiscount (s - s') 1

private theorem tiling_sum_bound {s s' M : ℝ} (hs' : 0 < s') (hss : s' < s)
    (hM : 0 ≤ M) (H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n)
    (hBound : ∀ n, H n ≤ Real.rpow 3 (2 * s' * (n : ℝ)) * M)
    (hSum : Summable (fun n => geometricWeight s 1 n * Real.rpow (H n) (1 / 2))) :
    (∑' n, geometricWeight s 1 n * Real.rpow (H n) (1 / 2)) ^ 2 ≤
      tiling_factor s s' ^ 2 * M := by
  have hs : 0 < s := hs'.trans hss
  have hds : 0 < s - s' := sub_pos.mpr hss
  have hdisc : 0 < Homogenization.geometricDiscount (s - s') 1 :=
    Homogenization.geometricDiscount_pos (by simpa using hds)
  have hf : 0 ≤ tiling_factor s s' :=
    div_nonneg (Homogenization.geometricDiscount_pos (by simpa using hs)).le hdisc.le
  let B := tiling_factor s s' * Real.rpow M (1 / 2)
  have hterm (n : ℕ) : geometricWeight s 1 n * Real.rpow (H n) (1 / 2) ≤
      Homogenization.geometricWeight (s - s') 1 n * B := by
    have hr : Real.rpow (H n) (1 / 2) ≤
        Real.rpow 3 (s' * (n : ℝ)) * Real.rpow M (1 / 2) := by
      have hh := Real.rpow_le_rpow (hH n) (hBound n) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      have h3 : 0 ≤ (3 : ℝ) := by norm_num
      change (H n) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ (2 * s' * (n : ℝ)) * M) ^ (1 / 2 : ℝ) at hh
      rw [Real.mul_rpow (Real.rpow_nonneg h3 _) hM,
        ← Real.rpow_mul h3,
        show 2 * s' * (n : ℝ) * (1 / 2) = s' * (n : ℝ) by ring] at hh
      exact hh
    refine (mul_le_mul_of_nonneg_left hr ?_).trans_eq ?_
    · rw [geometricWeight_eq_old]
      exact Homogenization.geometricWeight_nonneg n (by simpa using hs.le)
    · rw [geometricWeight_eq_old, Homogenization.geometricWeight_one_eq,
        Homogenization.geometricWeight_one_eq]
      dsimp [B, tiling_factor]
      have h3 : (0 : ℝ) < 3 := by norm_num
      have he : (3 : ℝ) ^ (-s * (n : ℝ)) * 3 ^ (s' * (n : ℝ)) =
          3 ^ (-(s - s') * (n : ℝ)) := by
        rw [← Real.rpow_add h3]
        congr 1
        ring
      calc
        _ = Homogenization.geometricDiscount s 1 *
            ((3 : ℝ) ^ (-s * (n : ℝ)) * 3 ^ (s' * (n : ℝ))) * M ^ (1 / 2 : ℝ) := by
          ring
        _ = _ := by
          rw [he]
          field_simp [hdisc.ne']
  have hmean : (∑' n, geometricWeight s 1 n * Real.rpow (H n) (1 / 2)) ≤ B := by
    calc
      _ ≤ ∑' n, Homogenization.geometricWeight (s - s') 1 n * B :=
        hSum.tsum_le_tsum hterm
          ((Homogenization.summable_geometricWeight_one (s := s - s') hds).mul_right B)
      _ = B := by rw [tsum_mul_right, Homogenization.tsum_geometricWeight_one_eq_one hds, one_mul]
  have hmean0 : 0 ≤ ∑' n, geometricWeight s 1 n * Real.rpow (H n) (1 / 2) := by
    refine tsum_nonneg fun n => mul_nonneg ?_ (Real.rpow_nonneg (hH n) _)
    rw [geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg n (by simpa using hs.le)
  calc
    _ ≤ B ^ 2 := pow_le_pow_left₀ hmean0 hmean 2
    _ = _ := by
      rw [show B = tiling_factor s s' * Real.rpow M (1 / 2) from rfl, mul_pow,
        Homogenization.sq_rpow_half_eq_self_of_nonneg hM]

/-- The upper and inverse lower ellipticity of a cube are bounded by the
respective maxima on its depth-`k` tiles. The constant depends only on the two
scale indices. -/
theorem tiling_ellipticity {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (_hs : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (Q : TriadicCube d)
      (k : ℕ) (a : TriadicCoeffFamily d),
      LambdaSq Q s (.finite 1) a ≤ C *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => LambdaSq W s' (.finite 1) a) ∧
      (lambdaSq Q s (.finite 1) a)⁻¹ ≤ C *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => (lambdaSq W s' (.finite 1) a)⁻¹) := by
  refine ⟨tiling_factor s s' ^ 2, sq_nonneg _, ?_⟩
  intro d hd Q k a
  have hs : 0 < s := hs'.trans hss
  have hone : (1 : ℝ) ≤ 1 := le_rfl
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  constructor
  · have hM := finsetSupReal_nonneg (descendantsAtScale Q (Q.scale - (k : ℤ)))
      (fun W => LambdaSq W s' (.finite 1) a) (fun W _ => LambdaSq_finite_nonneg W a hs' hone)
    have h := tiling_sum_bound hs' hss hM
      (fun n => maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a)
      (fun n => maxDescendantBMatrixNormAtScale_nonneg Q (hk n) a)
      (tiling_depth_bound Q k (fun W => coarseBMatrixNorm W a) _ s' hs'
        (fun W => coarseBMatrixNorm_nonneg W a)
        (fun W => oneCube_b_le_LambdaSq_finite W a hs' hone)
        (fun h₁ h₂ => maxDescendantBMatrixNormAtScale_le_of_le a Q h₁ h₂)
        (fun h => descendant_LambdaSq_finite_le a h hs' hone))
      (by simpa only using summable_B_series_pointwiseCoeffField Q a hs zero_lt_one)
    rw [← LambdaSqFinite_rpow_q_div_two_eq_tsum Q s 1 a zero_lt_one (by positivity),
      Homogenization.sq_rpow_half_eq_self_of_nonneg (LambdaSq_finite_nonneg Q a hs hone)] at h
    exact h
  · have hM := finsetSupReal_nonneg (descendantsAtScale Q (Q.scale - (k : ℤ)))
      (fun W => (lambdaSq W s' (.finite 1) a)⁻¹)
      (fun W _ => inv_nonneg.mpr (lambdaSq_finite_nonneg W a hs' hone))
    have h := tiling_sum_bound hs' hss hM
      (fun n => maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a)
      (fun n => maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (hk n) a)
      (tiling_depth_bound Q k (fun W => coarseSigmaStarInvMatrixNorm W a) _ s' hs'
        (fun W => coarseSigmaStarInvMatrixNorm_nonneg W a)
        (fun W => oneCube_sigmaStarInv_le_lambdaSq_finite_inv W a hs' hone)
        (fun h₁ h₂ => maxDescendantSigmaStarInvMatrixNormAtScale_le_of_le a Q h₁ h₂)
        (fun h => descendant_lambdaSq_finite_inv_le a h hs' hone))
      (by simpa only using summable_sigmaStarInv_series_pointwiseCoeffField Q a hs zero_lt_one)
    have he := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q s 1 a zero_lt_one (by positivity)
    change (lambdaSq Q s (.finite 1) a) ^ (-(1 : ℝ) / 2) = _ at he
    rw [show (-(1 : ℝ)) / 2 = -(1 / 2) by ring, Real.rpow_neg_eq_inv_rpow] at he
    rw [← he] at h
    change (Real.rpow ((lambdaSq Q s (.finite 1) a)⁻¹) (1 / 2)) ^ 2 ≤ _ at h
    rw [Homogenization.sq_rpow_half_eq_self_of_nonneg
      (inv_nonneg.mpr (lambdaSq_finite_nonneg Q a hs hone))] at h
    exact h

/-- Lemma 4.6(iii): the ellipticity of a cube is bounded by the ellipticities of its tiles. -/
theorem tiling_part_iii {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (Q : TriadicCube d)
      (k : ℕ) (a : TriadicCoeffFamily d),
      LambdaSq Q s (.finite 1) a ≤ C *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => LambdaSq W s' (.finite 1) a) ∧
      (lambdaSq Q s (.finite 1) a)⁻¹ ≤ C *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => (lambdaSq W s' (.finite 1) a)⁻¹) ∧
      ∀ s₀ : {r : ℝ // 0 < r}, relativeCoarseEllipticity Q a s s₀ ≤ 2 * C *
        finsetSupReal (descendantsAtScale Q (Q.scale - (k : ℤ)))
          (fun W => relativeCoarseEllipticity W a s' s₀) := by
  obtain ⟨C, hC, h⟩ := tiling_ellipticity hs' hss hs
  refine ⟨C, hC, fun Q k a => ?_⟩
  obtain ⟨hUpper, hLower⟩ := h Q k a
  refine ⟨hUpper, hLower, fun s₀ => ?_⟩
  let T := descendantsAtScale Q (Q.scale - (k : ℤ))
  let Z := fun W => relativeCoarseEllipticity W a s' s₀
  let B := fun W => LambdaSq W s' (.finite 1) a
  let S := fun W => (lambdaSq W s' (.finite 1) a)⁻¹
  let t := (s₀ : ℝ)
  have ht : 0 ≤ t := s₀.property.le
  have hti : 0 ≤ t⁻¹ := inv_nonneg.mpr ht
  have hT : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg k))
  have hB : ∀ W, t⁻¹ * B W ≤ Z W := fun W => le_add_of_nonneg_right
    (mul_nonneg ht (inv_nonneg.mpr (lambdaSq_finite_nonneg W a hs' le_rfl)))
  have hS : ∀ W, t * S W ≤ Z W := fun W => le_add_of_nonneg_left
    (mul_nonneg hti (LambdaSq_finite_nonneg W a hs' le_rfl))
  have hmax {f : TriadicCube _ → ℝ} {c : ℝ}
      (hf : ∀ W, c * f W ≤ Z W) : c * finsetSupReal T f ≤ finsetSupReal T Z := by
    obtain ⟨W, hW, hmaxW⟩ := Finset.exists_mem_eq_sup' hT f
    have he : finsetSupReal T f = f W := by
      unfold finsetSupReal
      apply le_antisymm
      · change finsetSupReal T f ≤ f W
        exact finsetSupReal_le T hT (fun R hR => hmaxW ▸ Finset.le_sup' f hR)
      · exact le_csSup ((Set.toFinite _).image f).bddAbove ⟨W, hW, rfl⟩
    rw [he]
    exact (hf W).trans
      (le_csSup ((Set.toFinite _).image Z).bddAbove ⟨W, hW, rfl⟩)
  have hBT : t⁻¹ * finsetSupReal T B ≤ finsetSupReal T Z := hmax hB
  have hST : t * finsetSupReal T S ≤ finsetSupReal T Z := hmax hS
  change t⁻¹ * LambdaSq Q s (.finite 1) a + t * (lambdaSq Q s (.finite 1) a)⁻¹ ≤
    2 * C * finsetSupReal T Z
  calc
    _ ≤ t⁻¹ * (C * finsetSupReal T B) + t * (C * finsetSupReal T S) :=
      add_le_add (mul_le_mul_of_nonneg_left hUpper hti) (mul_le_mul_of_nonneg_left hLower ht)
    _ = C * (t⁻¹ * finsetSupReal T B + t * finsetSupReal T S) := by ring
    _ ≤ C * (finsetSupReal T Z + finsetSupReal T Z) :=
      mul_le_mul_of_nonneg_left (add_le_add hBT hST) hC
    _ = _ := by ring

end SpontaneousStochasticity.Tiling
