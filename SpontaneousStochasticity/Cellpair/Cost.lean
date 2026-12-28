module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Homogenization.Ambient.HilbertFinite
import Homogenization.Book.Ch02.Theorems.MatrixPositivity
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # The cell cost is the maximum of the pure-current quadratic form -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02

/-- The pure-current coarse form is the quadratic form of the inverse
effective symmetric coefficient. -/
theorem cellpair_coarse_quadratic_pure_current {d : ℕ} (U : Domain d)
    (a : CoeffOn U) (b : Vec d) :
    blockVecDot (0, b) (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) (0, b)) =
      vecDot b (matVecMul (Book.Ch02.sigmaStarInvCoarse U a) b) := by
  simp only [blockVecDot, blockMatVecMul, Book.Ch02.coarseBlockMatrix,
    blockMatrixOfCoarseMatrices, vecDot_zero_left, matVecMul_zero, zero_add,
    coarseMatrices_sigmaStarInv]

private theorem exists_cellpair_matrixNorm_eq_quadratic {d : ℕ} [NeZero d]
    {A : Mat d} (hA : A.PosSemidef) :
    ∃ b : HilbertVec d, ‖b‖ = 1 ∧
      vecDot b.toVec (matVecMul A b.toVec) = matrixOperatorNorm A := by
  let f (x : HilbertVec d) := vecDot x.toVec (matVecMul A x.toVec)
  have hc : Continuous f := by
    have h : f = fun x => inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
      funext x
      simp only [f, HilbertVec.inner_def]
      have he : Matrix.toEuclideanCLM (𝕜 := ℝ) A x =
          HilbertVec.ofVec (matVecMul A x.toVec) := by
        conv_lhs => rw [← HilbertVec.ofVec_toVec x]
        exact Matrix.toEuclideanCLM_toLp A x.toVec
      rw [he, HilbertVec.toVec_ofVec]
    rw [h]
    exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
  obtain ⟨b, hb, hmax⟩ :=
    (isCompact_sphere (0 : HilbertVec d) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hb1 : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb
  have h0 : 0 ≤ f b := by
    exact hA.dotProduct_mulVec_nonneg b.toVec
  have hbound : MatLoewnerLE A (f b • (1 : Mat d)) := by
    intro x
    rw [vecDot_matVecMul_smul_one]
    by_cases hx : x = 0
    · simp only [hx, vecNormSq, vecDot_zero_left, mul_zero, le_refl]
    let t := ‖HilbertVec.ofVec x‖
    have ht : 0 < t := by
      refine norm_pos_iff.mpr ?_
      intro h
      apply hx
      exact (HilbertVec.toVec_ofVec x).symm.trans (congrArg HilbertVec.toVec h)
    let y : HilbertVec d := t⁻¹ • HilbertVec.ofVec x
    have hy1 : ‖y‖ = 1 := by
      rw [show ‖y‖ = ‖t⁻¹‖ * t from norm_smul _ _, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne']
    have hy : y ∈ Metric.sphere (0 : HilbertVec d) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hy1
    have hymax : f y ≤ f b := hmax hy
    change vecDot (t⁻¹ • x) (matVecMul A (t⁻¹ • x)) ≤ f b at hymax
    rw [matVecMul_smul, vecDot_smul_left, vecDot_smul_right] at hymax
    have hs := mul_le_mul_of_nonneg_left hymax (sq_nonneg t)
    have htid : t ^ 2 * (t⁻¹ * (t⁻¹ * vecDot x (matVecMul A x))) =
        vecDot x (matVecMul A x) := by field_simp [ht.ne']
    rw [htid] at hs
    have ht2 : t ^ 2 = vecNormSq x := HilbertVec.norm_sq_ofVec x
    rw [ht2] at hs
    linarith only [hs]
  have hle : matrixOperatorNorm A ≤ f b := by
    have hpos : (f b • (1 : Mat d)).PosSemidef := Matrix.PosSemidef.one.smul h0
    have h := matrixOperatorNorm_le_of_matLoewnerLE_of_posSemidef hA hpos hbound
    rwa [matrixOperatorNorm_smul_one_eq_of_nonneg h0] at h
  have hge : f b ≤ matrixOperatorNorm A := by
    have h := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hA b.toVec
    have hsq : vecNormSq b.toVec = 1 := by
      unfold vecNormSq
      rw [← HilbertVec.norm_sq_eq_vecDot, hb1, one_pow]
    simpa only [hsq, mul_one] using h
  exact ⟨b, hb1, le_antisymm hge hle⟩

/-- The maximum over unit currents equals the operator norm of the
pure-current block. This applies to either sign through the choice of
coefficient field. -/
theorem isGreatest_cellpair_pure_current {d : ℕ} [NeZero d] (U : Domain d) (a : CoeffOn U) :
    IsGreatest
      {s | ∃ b : HilbertVec d, ‖b‖ = 1 ∧ s =
        blockVecDot (0, b.toVec)
          (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) (0, b.toVec))}
      (matrixNorm (Book.Ch02.sigmaStarInvCoarse U a)) := by
  let A := Book.Ch02.sigmaStarInvCoarse U a
  have hA := (sigmaStarInvCoarse_posDef U a).posSemidef
  obtain ⟨b, hb, hval⟩ := exists_cellpair_matrixNorm_eq_quadratic hA
  refine ⟨⟨b, hb, ?_⟩, ?_⟩
  · rw [cellpair_coarse_quadratic_pure_current]
    exact hval.symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [cellpair_coarse_quadratic_pure_current]
    have h := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hA x.toVec
    have hsq : vecNormSq x.toVec = 1 := by
      unfold vecNormSq
      rw [← HilbertVec.norm_sq_eq_vecDot, hx, one_pow]
    change _ ≤ matrixOperatorNorm A
    simpa only [A, hsq, mul_one] using h

end SpontaneousStochasticity.Cellpair
