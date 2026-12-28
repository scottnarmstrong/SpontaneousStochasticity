module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Tiling.Maximum
import SpontaneousStochasticity.Tiling.MixedBlock
import SpontaneousStochasticity.Tiling.Transpose
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Series
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization
import Algsuperdiff.Section3.Provider.ErrorComparison.OneCube

/-! # The unperturbed defect and ellipticity on descendants of a tile -/

public section

namespace SpontaneousStochasticity.Composite

open Homogenization (TriadicCube Vec Mat scalarMatrix vecNormSq vecNormSq_smul matVecMul
  matTranspose vecDot vecDot_matVecMul_transpose vecDot_add_right vecDot_comm
  vecDot_smul_left vecDot_smul_right descendantsAtScale descendantsAtScale_nonempty)
open Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

private theorem block_normalized_response_le {d : ℕ} (U : Domain d)
    (a : CoeffOn U) (s : {r : ℝ // 0 < r}) (e : Vec d) (he : vecNormSq e = 1) :
    responseJ U a ((Real.sqrt s.1)⁻¹ • e) (Real.sqrt s.1 • e) ≤
      s.1⁻¹ * matrixNorm (bCoarse U a) + s.1 * matrixNorm (sigmaStarInvCoarse U a) := by
  let B := bCoarse U a
  let S := sigmaStarInvCoarse U a
  let K := kappaCoarse U a
  let t := Real.sqrt s.1
  have ht : 0 < t := Real.sqrt_pos.2 s.2
  have htsq : t ^ 2 = s.1 := Real.sq_sqrt s.2.le
  have hsym : matTranspose S = S := (sigmaStarInvCoarse_isSymm U a).eq
  have hcross : vecDot e (matVecMul (matTranspose K * S) e) =
      vecDot (matVecMul K e) (matVecMul S e) := by
    rw [← Homogenization.matVecMul_mul, vecDot_matVecMul_transpose]
  have hdiag : vecDot e (matVecMul B e) =
      vecDot e (matVecMul (sigmaCoarse U a) e) +
        vecDot (matVecMul K e) (matVecMul S (matVecMul K e)) := by
    change vecDot e (matVecMul (bCoarse U a) e) = _
    rw [bCoarse, CoarseMatrices.b, coarseMatrices_sigma, coarseMatrices_kappa,
      coarseMatrices_sigmaStarInv, Homogenization.add_matVecMul, vecDot_add_right,
      ← Homogenization.matVecMul_mul, ← Homogenization.matVecMul_mul, vecDot_matVecMul_transpose]
  have hswap : vecDot (matVecMul K e) (matVecMul S e) =
      vecDot e (matVecMul S (matVecMul K e)) := by
    rw [← hsym, vecDot_matVecMul_transpose, hsym, vecDot_comm]
  have hform : responseJ U a (t⁻¹ • e) (t • e) =
      (1 / 2 : ℝ) * (s.1⁻¹ * vecDot e (matVecMul B e)) +
      (1 / 2 : ℝ) * (s.1 * vecDot e (matVecMul S e)) +
      vecDot e (matVecMul (matTranspose K * S) e) - 1 := by
    rw [responseJ_eq_coarseMatrices_formula_canonical, Homogenization.matVecMul_add,
      Homogenization.vecDot_add_left, vecDot_add_right, vecDot_add_right]
    simp only [Homogenization.matVecMul_smul, Homogenization.vecDot_smul_left,
      Homogenization.vecDot_smul_right]
    rw [show s.1⁻¹ = t⁻¹ ^ 2 by rw [inv_pow, htsq], ← htsq, hdiag, hcross, hswap,
      show vecDot e e = 1 from he]
    field_simp [ht.ne']
    ring
  have hb := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef (bCoarse_posSemidef U a) e
  have hs := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef
    (sigmaStarInvCoarse_posDef U a).posSemidef e
  have hm := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (matTranspose K * S) e
  simp only [he, mul_one, ← matrixNorm_eq_matrixOperatorNorm] at hb hs hm
  have hM := Tiling.tiling_mixed_block_bound U a
  have hBS : (s.1⁻¹ * matrixNorm B) * (s.1 * matrixNorm S) = matrixNorm B * matrixNorm S := by
    field_simp [s.2.ne']
  have hb₀ : 0 ≤ s.1⁻¹ * matrixNorm B := mul_nonneg (inv_nonneg.mpr s.2.le) (matrixNorm_nonneg _)
  have hs₀ : 0 ≤ s.1 * matrixNorm S := mul_nonneg s.2.le (matrixNorm_nonneg _)
  have hmean : Real.sqrt (matrixNorm B * matrixNorm S) ≤ (s.1⁻¹ * matrixNorm B + s.1 * matrixNorm S) / 2 := by
    rw [← hBS]
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (add_nonneg hb₀ hs₀) (by norm_num), ?_⟩
    nlinarith only [sq_nonneg (s.1⁻¹ * matrixNorm B - s.1 * matrixNorm S)]
  have hh := (le_abs_self _).trans (hm.trans (hM.trans hmean))
  have hhB := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr s.2.le)
  have hhS := mul_le_mul_of_nonneg_left hs s.2.le
  change responseJ U a (t⁻¹ • e) (t • e) ≤ _
  rw [hform]
  change _ ≤ s.1⁻¹ * matrixNorm B + s.1 * matrixNorm S
  linarith only [hhB, hhS, hh]

private theorem block_normalized_defect_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s : {r : ℝ // 0 < r}) :
    normalizedBlockResponseMax Q a (scalarMatrix s.1) ≤
      s.1⁻¹ * coarseBMatrixNorm Q a + s.1 * coarseSigmaStarInvMatrixNorm Q a := by
  obtain ⟨e, he, hj | hj⟩ := Tiling.tiling_cubeDefect_attained_scalar Q a s
  · rw [hj]
    exact block_normalized_response_le (cubeDomain Q) (a.coeffOn Q) s e he
  · rw [hj]
    simpa only [coarseBMatrixNorm, coarseSigmaStarInvMatrixNorm, ← matrixNorm_eq_matrixOperatorNorm,
      Tiling.tiling_b_transpose, Tiling.tiling_sigmaInv_transpose] using
      block_normalized_response_le (cubeDomain Q) (a.coeffOn Q).transpose s e he

/-- At the same scale index and summability order two, the squared defect
is bounded by the sum of the two relative ellipticity factors. -/
theorem composite_defect_sq_le_ellipticity_two {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {s : ℝ} (hs : 0 < s) :
    (HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix s₀.1)) ^ 2 ≤
      s₀.1⁻¹ * LambdaSq Q s (.finite 2) a + s₀.1 * (lambdaSq Q s (.finite 2) a)⁻¹ := by
  let H n := maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a (scalarMatrix s₀.1)
  let B n := maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a
  let S n := maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a
  let w n := geometricWeight s 2 n
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hn (n : ℕ) : H n ≤ s₀.1⁻¹ * B n + s₀.1 * S n := by
    apply finsetSupReal_le _ (descendantsAtScale_nonempty Q (hk n))
    intro R hR
    refine (block_normalized_defect_le R a s₀).trans (add_le_add ?_ ?_)
    · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr s₀.2.le)
      unfold B maxDescendantBMatrixNormAtScale finsetSupReal
      exact le_csSup ((Set.toFinite _).image (fun T => coarseBMatrixNorm T a)).bddAbove ⟨R, hR, rfl⟩
    · apply mul_le_mul_of_nonneg_left _ s₀.2.le
      unfold S maxDescendantSigmaStarInvMatrixNormAtScale finsetSupReal
      exact le_csSup ((Set.toFinite _).image (fun T => coarseSigmaStarInvMatrixNorm T a)).bddAbove ⟨R, hR, rfl⟩
  have hB : Summable (fun n => w n * B n) := by
    have h := summable_B_series_pointwiseCoeffField Q a hs (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hS : Summable (fun n => w n * S n) := by
    have h := summable_sigmaStarInv_series_pointwiseCoeffField Q a hs (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hH : Summable (fun n => w n * H n) :=
    summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale Q a (scalarMatrix s₀.1) hs
  have hl (n : ℕ) : w n * H n ≤ s₀.1⁻¹ * (w n * B n) + s₀.1 * (w n * S n) := by
    have hw : 0 ≤ w n := by
      change 0 ≤ geometricWeight s 2 n
      rw [geometricWeight_eq_old]
      exact Homogenization.geometricWeight_nonneg n (mul_nonneg hs.le (by norm_num))
    exact (mul_le_mul_of_nonneg_left (hn n) hw).trans_eq (by ring)
  have hsum := hH.tsum_le_tsum hl ((hB.mul_left s₀.1⁻¹).add (hS.mul_left s₀.1))
  rw [(hB.mul_left s₀.1⁻¹).tsum_add (hS.mul_left s₀.1), tsum_mul_left, tsum_mul_left] at hsum
  rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs]
  have hB' := LambdaSqFinite_rpow_q_div_two_eq_tsum Q s 2 a (by norm_num) (by positivity)
  have hS' := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q s 2 a (by norm_num) (by positivity)
  norm_num at hB' hS'
  simp only [Real.rpow_neg_one] at hS'
  rw [LambdaSq_finite, lambdaSq_finite, hB', hS']
  exact hsum

private theorem block_scale_rms_le_max {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : Mat d) {k : ℤ} (hk : k ≤ Q.scale) :
    scaleResponseAtScale Q k (.finite 2) a s₀ ≤ scaleResponseAtScale Q k .infinity a s₀ := by
  let T := descendantsAtScale Q k
  let D := fun R => normalizedBlockResponseMax R a s₀
  let M := maxDescendantNormalizedBlockResponseAtScale Q k a s₀
  have hc : 0 < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (descendantsAtScale_nonempty Q hk)
  have hD (R : TriadicCube d) (hR : R ∈ T) : D R ≤ M :=
    normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a s₀ hR
  change Real.rpow ((T.card : ℝ)⁻¹ * ∑ R ∈ T, Real.rpow (D R) (2 / 2)) (1 / 2) ≤
    Real.rpow M (1 / 2)
  have hpow (x : ℝ) : Real.rpow x (2 / 2) = x := by norm_num
  simp_rw [hpow]
  apply Real.rpow_le_rpow
  · exact mul_nonneg (inv_nonneg.mpr hc.le)
      (Finset.sum_nonneg fun R _ => normalizedBlockResponseMax_nonneg R a s₀)
  · calc
      _ ≤ (T.card : ℝ)⁻¹ * ∑ _R ∈ T, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hD) (inv_nonneg.mpr hc.le)
      _ = M := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · norm_num

/-- Replacing the root mean square over each depth by its maximum can
only increase the defect with summability exponent two. -/
theorem composite_defect_rms_le_max {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : Mat d) {s : ℝ} (hs : 0 < s) :
    HomogenizationErrorOnCube Q s (.finite 2) (.finite 2) a s₀ ≤
      HomogenizationErrorOnCube Q s .infinity (.finite 2) a s₀ := by
  let term (p : MultiscaleExponent) (n : ℕ) :=
    geometricWeight s 2 n * Real.rpow (scaleResponseAtScale Q (Q.scale - (n : ℤ)) p a s₀) 2
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hw (n : ℕ) : 0 ≤ geometricWeight s 2 n := by
    rw [geometricWeight_eq_old]
    exact Homogenization.geometricWeight_nonneg n (mul_nonneg hs.le (by norm_num))
  have hterm (n : ℕ) : 0 ≤ term (.finite 2) n := by
    change 0 ≤ geometricWeight s 2 n * (scaleResponseAtScale Q (Q.scale - (n : ℤ))
      (.finite 2) a s₀) ^ (2 : ℝ)
    rw [Real.rpow_two]
    exact mul_nonneg (hw n) (sq_nonneg _)
  have hle (n : ℕ) : term (.finite 2) n ≤ term .infinity n := by
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact Real.rpow_le_rpow (by
      unfold scaleResponseAtScale
      exact Real.rpow_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun R _ =>
          Real.rpow_nonneg (normalizedBlockResponseMax_nonneg R a s₀) _)) _)
      (block_scale_rms_le_max Q a s₀ (hk n)) (by norm_num)
  have hsum : Summable (term .infinity) := by
    have hh (n : ℕ) : term .infinity n = geometricWeight s 2 n *
        maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a s₀ := by
      exact congrArg (geometricWeight s 2 n * ·) (scaleResponseAtScale_infinity_rpow_two_eq Q (hk n) a s₀)
    rw [funext hh]
    exact summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale Q a s₀ hs
  change Real.rpow (∑' n, term (.finite 2) n) (1 / 2) ≤ Real.rpow (∑' n, term .infinity n) (1 / 2)
  exact Real.rpow_le_rpow (tsum_nonneg hterm)
    ((Summable.of_nonneg_of_le hterm hle hsum).tsum_le_tsum hle hsum) (by norm_num)

/-- The two descendant losses used in the block sensitivity bound, with
the common factor 3 raised to the depth divided by 256. -/
theorem composite_block_descendant_base {d : ℕ} [NeZero d] (W U : TriadicCube d) (j : ℕ)
    (hU : U ∈ descendantsAtScale W (W.scale - (j : ℤ)))
    (a : TriadicCoeffFamily d) (σ : {r : ℝ // 0 < r}) :
    let s := (1 / 512 : ℝ)
    let Lminus := σ.1 * (lambdaSq W s (.finite 2) a)⁻¹
    let Lplus := σ.1⁻¹ * LambdaSq W s (.finite 2) a
    σ.1 * (lambdaSq U s (.finite 2) a)⁻¹ ≤
      (3 : ℝ) ^ ((j : ℝ) / 256) * Lminus ∧
    (HomogenizationErrorOnCube U s (.finite 2) (.finite 2) a (scalarMatrix σ.1)) ^ 2 ≤
      (3 : ℝ) ^ ((j : ℝ) / 256) * (Lplus + Lminus) := by
  intro s Lminus Lplus
  have hs : 0 < s := by norm_num [s]
  have hk : W.scale - (j : ℤ) ≤ W.scale := sub_le_self _ (Int.natCast_nonneg j)
  have he : (W.scale - (W.scale - (j : ℤ))).toNat = j := by omega
  have hpow : multiscaleDescendantWeight W (W.scale - (j : ℤ)) s = (3 : ℝ) ^ ((j : ℝ) / 256) := by
    rw [← old_descendantWeight_eq_multiscaleDescendantWeight W hk, he]
    congr 1
    dsimp only [s]
    ring
  constructor
  · have h := descendant_lambdaSq_finite_inv_le a hU hs (by norm_num : (1 : ℝ) ≤ 2)
    rw [hpow] at h
    exact (mul_le_mul_of_nonneg_left h σ.2.le).trans_eq (by dsimp only [Lminus]; ring)
  · let E (Q : TriadicCube d) :=
      HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix σ.1)
    have hmono := composite_defect_rms_le_max U a (scalarMatrix σ.1) hs
    have hEU : E U ≤ (3 : ℝ) ^ (s * (j : ℝ)) * E W := by
      have h := Algsuperdiff.Section3.Provider.ErrorComparison.homogenizationErrorOnCube_infinity_finite_le_of_mem_descendantsAtScale
          a (scalarMatrix σ.1) hs (by norm_num : (1 : ℝ) ≤ 2) hU
      change E U ≤ Real.rpow 3 (s * (j : ℝ)) * E W
      rw [he] at h
      exact h
    have hpos : 0 ≤ HomogenizationErrorOnCube U s (.finite 2) (.finite 2) a (scalarMatrix σ.1) := by
      change 0 ≤ Real.rpow _ _
      apply Real.rpow_nonneg
      apply tsum_nonneg
      intro n
      have hw : 0 ≤ geometricWeight s 2 n := by
        rw [geometricWeight_eq_old]
        exact Homogenization.geometricWeight_nonneg n (mul_nonneg hs.le (by norm_num))
      exact mul_nonneg hw (by
        exact Real.rpow_nonneg (Real.rpow_nonneg
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun R _ =>
            Real.rpow_nonneg (normalizedBlockResponseMax_nonneg R a (scalarMatrix σ.1)) _)) _) _)
    have hsq := pow_le_pow_left₀ hpos (hmono.trans hEU) 2
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    rw [show s * (j : ℝ) * (2 : ℕ) = (j : ℝ) / 256 by dsimp only [s]; ring] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left (composite_defect_sq_le_ellipticity_two W a σ hs)
      (Real.rpow_nonneg (by norm_num) _))

end SpontaneousStochasticity.Composite
