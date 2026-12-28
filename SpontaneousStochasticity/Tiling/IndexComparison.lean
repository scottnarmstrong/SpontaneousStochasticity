module

public import SpontaneousStochasticity.Tiling.Index
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite

/-! # Dimension-independent comparison of relative ellipticity and defect -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube Vec Mat vecNormSq vecNormSq_smul vecDot matVecMul scalarMatrix
  blockMatVecMul blockVecDot blockReflect matVecMul_smul vecDot_smul_left vecDot_smul_right
  matVecMul_scalarMatrix matVecMul_zero MatLoewnerLE)
open Homogenization.Book.Ch02
open SpontaneousStochasticity.CoarseObservables (relativeCoarseEllipticity)

private theorem tiling_probe_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {σ : ℝ} (hσ : 0 < σ) (e : Vec d) (he : vecNormSq e = 1) :
    σ⁻¹ * vecDot e (matVecMul (bCoarse (cubeDomain Q) (a.coeffOn Q)) e) +
      σ * vecDot e (matVecMul (sigmaStarInvCoarse (cubeDomain Q) (a.coeffOn Q)) e) ≤
      2 * (1 + normalizedBlockResponseMax Q a (scalarMatrix σ)) := by
  let U := cubeDomain Q
  let b := a.coeffOn Q
  let r := Real.sqrt σ
  have hr : r ^ 2 = σ := Real.sq_sqrt hσ.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hri : r⁻¹ ^ 2 = σ⁻¹ := by rw [inv_pow, hr]
  have hprod : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
  let P : Homogenization.BlockVec d := (r⁻¹ • e, 0)
  let P' : Homogenization.BlockVec d := (r • e, 0)
  have hPP' : blockMatVecMul (constantBlockMatrix (scalarMatrix σ)) P = P' := by
    rw [constantBlockMatrix_scalarMatrix hσ]
    have hσr : σ * r⁻¹ = r := by rw [← hr, pow_two, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
    have hzero : matVecMul (0 : Mat d) (r⁻¹ • e) = 0 := by
      ext i
      simp [Homogenization.matVecMul]
    simp [P, P', blockMatVecMul, matVecMul_zero, matVecMul_scalarMatrix, scalarMatrix,
      smul_smul, hσr, hzero]
  have hd : blockVecDot P P' = 1 := by
    change vecDot (r⁻¹ • e) (r • e) + vecDot 0 (0 : Vec d) = 1
    rw [Homogenization.vecDot_zero_left, add_zero, vecDot_smul_left, vecDot_smul_right,
      ← mul_assoc, hprod, one_mul]
    exact he
  have hquad : blockVecDot P (blockMatVecMul (constantBlockMatrix (scalarMatrix σ)) P) = 1 := by
    rw [hPP', hd]
  have hmem := normalizedBlockResponseValueSet_mem_of_constantBlockQuadratic_eq_one
    Q a (Homogenization.isEllipticMatrix_scalarMatrix hσ) P hquad
  rw [hPP'] at hmem
  have hle := le_csSup
    (normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
      (Q := Q) (R := Q) (k := Q.scale) (a := a) (scalarMatrix σ)
      (by simp [Homogenization.descendantsAtScale_self])) hmem
  have hbook := blockCoarseMatrixTheory U b
  change doubledResponseJ U b P P' ≤ _ at hle
  rw [hbook.doubled_response_splitting, hbook.starred_inverse_formula,
    hbook.block_matrix_formula, hd] at hle
  simp only [P, P', blockMatVecMul, blockReflect, blockMatrixOfCoarseMatrices,
    matVecMul_zero, add_zero, blockVecDot, Homogenization.vecDot_zero_left, matVecMul_smul,
    vecDot_smul_left, vecDot_smul_right, ← mul_assoc, ← pow_two, hr, hri,
    coarseMatrices_sigmaStarInv, mul_zero] at hle
  change (1 / 2 : ℝ) * σ⁻¹ * vecDot e (matVecMul (bCoarse U b) e) +
    (1 / 2 : ℝ) * σ * vecDot e (matVecMul (sigmaStarInvCoarse U b) e) - 1 ≤
    normalizedBlockResponseMax Q a (scalarMatrix σ) at hle
  linarith only [hle]

/-- A bound on the quadratic form on the unit sphere gives the operator norm bound. -/
private theorem tiling_norm_le_of_unit_bound {d : ℕ} [NeZero d] {A : Mat d}
    (hA : A.PosSemidef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ e : Vec d, vecNormSq e = 1 → vecDot e (matVecMul A e) ≤ K) :
    matrixNorm A ≤ K := by
  have hle : MatLoewnerLE A (scalarMatrix K) := by
    intro x
    by_cases hz : x = 0
    · subst x
      simp [matVecMul_zero, vecDot]
    · let r := Real.sqrt (vecNormSq x)
      have hr : r ^ 2 = vecNormSq x := Real.sq_sqrt (Homogenization.vecNormSq_nonneg x)
      have hpos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (Homogenization.vecNormSq_nonneg x)
        (Ne.symm (fun hv => hz (Homogenization.vecNormSq_eq_zero hv))))
      let e := r⁻¹ • x
      have he : vecNormSq e = 1 := by
        rw [show e = r⁻¹ • x from rfl, vecNormSq_smul, inv_pow, ← hr]
        field_simp
      have hx : r • e = x := by
        rw [show e = r⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hmul := mul_le_mul_of_nonneg_left (h e he) (sq_nonneg r)
      rw [← hx, matVecMul_scalarMatrix]
      simp only [matVecMul_smul, vecDot_smul_left, vecDot_smul_right, ← mul_assoc, ← pow_two,
        show vecDot e e = 1 from he, mul_one]
      nlinarith only [hmul]
  have hPSD : (scalarMatrix K : Mat d).PosSemidef := by
    change (K • (1 : Mat d)).PosSemidef
    exact Matrix.PosSemidef.one.smul hK
  exact (matrixNorm_le_of_matLoewnerLE_of_posSemidef hA hPSD hle).trans_eq
    (by simpa only [matrixNorm_eq_matrixOperatorNorm, scalarMatrix] using
      (matrixOperatorNorm_smul_one_eq_of_nonneg (d := d) hK))

private theorem tiling_cube_norms_le_defect {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {σ : ℝ} (hσ : 0 < σ) :
    σ⁻¹ * coarseBMatrixNorm Q a ≤ 2 * (1 + normalizedBlockResponseMax Q a (scalarMatrix σ)) ∧
    σ * coarseSigmaStarInvMatrixNorm Q a ≤ 2 * (1 + normalizedBlockResponseMax Q a (scalarMatrix σ)) := by
  let U := cubeDomain Q
  let b := a.coeffOn Q
  let K := 2 * (1 + normalizedBlockResponseMax Q a (scalarMatrix σ))
  have hD := normalizedBlockResponseMax_nonneg Q a (scalarMatrix σ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb := bCoarse_posSemidef U b
  have hS := (sigmaStarInvCoarse_posDef U b).posSemidef
  have hquad {A : Mat d} (hA : A.PosSemidef) (e : Vec d) : 0 ≤ vecDot e (matVecMul A e) :=
    hA.dotProduct_mulVec_nonneg e
  constructor
  · have hnorm : matrixNorm (bCoarse U b) ≤ σ * K := by
      refine tiling_norm_le_of_unit_bound hb (mul_nonneg hσ.le hK) (fun e he => ?_)
      have hp := tiling_probe_le Q a hσ e he
      have h := le_trans
        (le_add_of_nonneg_right (mul_nonneg hσ.le (hquad hS e))) hp
      exact (div_le_iff₀ hσ).mp (by simpa only [div_eq_mul_inv, mul_comm σ⁻¹] using h)
        |>.trans_eq (mul_comm _ _)
    change σ⁻¹ * matrixNorm (bCoarse U b) ≤ K
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hσ).mpr (by simpa only [mul_comm σ] using hnorm)
  · have hnorm : matrixNorm (sigmaStarInvCoarse U b) ≤ K / σ := by
      refine tiling_norm_le_of_unit_bound hS (div_nonneg hK hσ.le) (fun e he => ?_)
      have hp := tiling_probe_le Q a hσ e he
      have h := le_trans
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hσ.le) (hquad hb e))) hp
      exact (le_div_iff₀ hσ).mpr (by simpa only [mul_comm σ] using h)
    change σ * matrixNorm (sigmaStarInvCoarse U b) ≤ K
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hσ).mp hnorm)
private theorem tiling_weighted_block_norm_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (σ : ℝ) {u : ℝ} (hu : 0 < u) (F : TriadicCube d → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ R, c * F R ≤ 2 * (1 + normalizedBlockResponseMax R a (scalarMatrix σ)))
    (hsum : Summable (fun n : ℕ => geometricWeight u 2 n *
      finsetSupReal (Homogenization.descendantsAtScale Q (Q.scale - (n : ℤ))) F)) :
    c * (∑' n : ℕ, geometricWeight u 2 n *
      finsetSupReal (Homogenization.descendantsAtScale Q (Q.scale - (n : ℤ))) F) ≤
      2 * (1 + (HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix σ)) ^ 2) := by
  let T (n : ℕ) := Homogenization.descendantsAtScale Q (Q.scale - (n : ℤ))
  let D (n : ℕ) := maxDescendantNormalizedBlockResponseAtScale Q
    (Q.scale - (n : ℤ)) a (scalarMatrix σ)
  let w := geometricWeight u 2
  have hk (n : ℕ) : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hterm (n : ℕ) : c * finsetSupReal (T n) F ≤ 2 * (1 + D n) := by
    have hT := Homogenization.descendantsAtScale_nonempty Q (hk n)
    obtain ⟨R, hR, hmax⟩ := Finset.exists_mem_eq_sup' hT F
    have he : finsetSupReal (T n) F ≤ F R :=
      finsetSupReal_le (T n) hT (fun W hW => hmax ▸ Finset.le_sup' F hW)
    have hD := normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale
      a (scalarMatrix σ) hR
    exact (mul_le_mul_of_nonneg_left he hc).trans ((hF R).trans (by linarith only [hD]))
  have hu2 : 0 < u * (2 : ℝ) := by positivity
  have hw (n : ℕ) : 0 ≤ w n := Homogenization.geometricWeight_nonneg n hu2.le
  have hwSum : Summable w := Homogenization.summable_geometricWeight hu2
  have hwD : Summable (fun n => w n * D n) :=
    Homogenization.summable_geometricWeight_mul_of_nonneg_of_le hu2
      (fun n => maxDescendantNormalizedBlockResponseAtScale_nonneg Q (hk n) a (scalarMatrix σ))
      (fun n => maxDescendantNormalizedBlockResponseAtScale_le_uniform Q (hk n) a (scalarMatrix σ))
  have hrow (n : ℕ) : c * (w n * finsetSupReal (T n) F) ≤ 2 * (w n + w n * D n) := by
    have h := mul_le_mul_of_nonneg_left (hterm n) (hw n)
    calc
      _ = w n * (c * finsetSupReal (T n) F) := by ring
      _ ≤ w n * (2 * (1 + D n)) := h
      _ = _ := by ring
  rw [← tsum_mul_left, homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hu]
  change (∑' n, c * (w n * finsetSupReal (T n) F)) ≤ 2 * (1 + ∑' n, w n * D n)
  calc
    _ ≤ ∑' n, 2 * (w n + w n * D n) :=
      (hsum.mul_left c).tsum_le_tsum hrow ((hwSum.add hwD).mul_left 2)
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_add hwSum hwD]
      congr 2
      exact Homogenization.tsum_geometricWeight_eq_one hu2

/-- The quantitative bound on the relative ellipticity in Lemma 4.6(ii). -/
theorem tiling_index_comparison {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {u : ℝ} (hu : 0 < u) :
    relativeCoarseEllipticity Q a (2 * u) s₀ ≤
      4 + 6 * (HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 := by
  let σ := (s₀ : ℝ)
  let E := HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix σ)
  have hσ : 0 < σ := s₀.property
  have hs2 : 0 ≤ u * (2 : ℝ) := by positivity
  have hB := tiling_weighted_block_norm_le Q a σ hu (fun R => coarseBMatrixNorm R a)
    (inv_nonneg.mpr hσ.le) (fun R => (tiling_cube_norms_le_defect R a hσ).1) (by
      have h := summable_B_series_pointwiseCoeffField Q a hu (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      simpa only [maxDescendantBMatrixNormAtScale, Real.rpow_one] using h)
  have hS := tiling_weighted_block_norm_le Q a σ hu (fun R => coarseSigmaStarInvMatrixNorm R a)
    hσ.le (fun R => (tiling_cube_norms_le_defect R a hσ).2) (by
      have h := summable_sigmaStarInv_series_pointwiseCoeffField Q a hu
        (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      simpa only [maxDescendantSigmaStarInvMatrixNormAtScale, Real.rpow_one] using h)
  change σ⁻¹ * LambdaSq Q (2 * u) (.finite 1) a +
    σ * (lambdaSq Q (2 * u) (.finite 1) a)⁻¹ ≤ 4 + 6 * E ^ 2
  have hBform := LambdaSqFinite_rpow_q_div_two_eq_tsum Q u 2 a (by norm_num) hs2
  have hSform := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q u 2 a (by norm_num) hs2
  norm_num at hBform hSform
  simp only [Real.rpow_neg_one] at hSform
  have hB' : σ⁻¹ * LambdaSq Q u (.finite 2) a ≤ 2 * (1 + E ^ 2) := by
    rw [LambdaSq_finite, hBform]
    exact hB
  have hS' : σ * (lambdaSq Q u (.finite 2) a)⁻¹ ≤ 2 * (1 + E ^ 2) := by
    rw [lambdaSq_finite, hSform]
    exact hS
  have h := tiling_index_weights Q a s₀ hu
  have ht := add_le_add (mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hσ.le))
    (mul_le_mul_of_nonneg_left h.2.1 hσ.le)
  exact ht.trans (by linarith only [hB', hS', sq_nonneg E])

/-- Lemma 4.6(ii): comparison of the indices, and the bound for the relative ellipticity. -/
theorem tiling_part_ii {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) {u : ℝ} (hu : 0 < u) :
    LambdaSq Q (2 * u) (.finite 1) a ≤ LambdaSq Q u (.finite 2) a ∧
    (lambdaSq Q (2 * u) (.finite 1) a)⁻¹ ≤ (lambdaSq Q u (.finite 2) a)⁻¹ ∧
    HomogenizationErrorOnCube Q (2 * u) .infinity (.finite 1) a (scalarMatrix s₀) ≤
      HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix s₀) ∧
    relativeCoarseEllipticity Q a (2 * u) s₀ ≤
      4 + 6 * (HomogenizationErrorOnCube Q u .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2 := by
  obtain ⟨hB, hS, hE⟩ := tiling_index_weights Q a s₀ hu
  exact ⟨hB, hS, hE, tiling_index_comparison Q a s₀ hu⟩

end SpontaneousStochasticity.Tiling
