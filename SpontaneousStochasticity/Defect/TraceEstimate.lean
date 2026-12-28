module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdas

/-! # The single-cube defect is bounded by the trace of the response form -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube scalarMatrix vecDot vecNormSq matVecMul
  ofFullBlockVec)
open Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison

private theorem finiteCutoff_responseTraceProbe {d : ℕ} (U : Domain d) (a : CoeffOn U)
    {s : ℝ} (hs : 0 < s) (x y : Vec d) :
    doubledResponseJ U a ((Real.sqrt s)⁻¹ • x, Real.sqrt s • y)
      (Real.sqrt s • x, (Real.sqrt s)⁻¹ • y) ≤
      vecDot x (matVecMul (s⁻¹ • bCoarse U a + s • sigmaStarInvCoarse U a - scalarMatrix 2) x) +
        vecDot y (matVecMul (s⁻¹ • bCoarse U a + s • sigmaStarInvCoarse U a - scalarMatrix 2) y) := by
  let c := Real.sqrt s
  have hc : 0 < c := Real.sqrt_pos.mpr hs
  have hcs : c * c = s := Real.mul_self_sqrt hs.le
  have hcsi : c⁻¹ * c⁻¹ = s⁻¹ := by rw [← mul_inv, hcs]
  have h := doubledResponseJ_scaledNormalizers_add_reflect_eq U a hc.ne' x y
  rw [hcs, hcsi] at h
  have hnon := doubledResponseJ_nonneg U a (c⁻¹ • x, c • (-y)) (c • x, c⁻¹ • (-y))
  change doubledResponseJ U a (c⁻¹ • x, c • y) (c • x, c⁻¹ • y) ≤ _
  refine (le_add_of_nonneg_right hnon).trans_eq (h.trans ?_)
  have hone (x : Vec d) : matVecMul (1 : Mat d) x = x := by
    funext i
    simp [matVecMul, Matrix.one_apply]
  simp only [sub_eq_add_neg, Homogenization.add_matVecMul, Homogenization.neg_matVecMul,
    Homogenization.smul_matVecMul, hone,
    Homogenization.vecDot_neg_right, Homogenization.vecDot_add_right, Homogenization.vecDot_smul_right,
    show vecDot x x = vecNormSq x from rfl, show vecDot y y = vecNormSq y from rfl]
  ring

/-- The diagonal trace bound used for the expectation of the cube defect.
Adding a probe and its reflection cancels the off-diagonal terms. -/
theorem finiteCutoff_cube_defect_le_trace {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    normalizedBlockResponseMax Q F (scalarMatrix s₀) ≤
      Matrix.trace ((s₀ : ℝ)⁻¹ • bCoarse (cubeDomain Q) (F.coeffOn Q) +
        (s₀ : ℝ) • sigmaStarInvCoarse (cubeDomain Q) (F.coeffOn Q) - scalarMatrix 2) := by
  let s := (s₀ : ℝ)
  let U := cubeDomain Q
  let a := F.coeffOn Q
  let K := s⁻¹ • bCoarse U a + s • sigmaStarInvCoarse U a - scalarMatrix 2
  have hsymm : K.IsHermitian := by
    have hB := (bCoarse_posDef U a).isHermitian
    have hS := (sigmaStarInvCoarse_posDef U a).isHermitian
    have hi : (scalarMatrix (d := d) 2).IsHermitian :=
      (Matrix.isHermitian_one (α := ℝ)).smul (show IsSelfAdjoint (2 : ℝ) from star_trivial _)
    exact ((hB.smul (by exact star_trivial _ : IsSelfAdjoint s⁻¹)).add
      (hS.smul (by exact star_trivial _ : IsSelfAdjoint s))).sub hi
  have hpos : K.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm
    intro x
    have h := finiteCutoff_responseTraceProbe U a s₀.2 x 0
    simp only [Homogenization.vecDot_zero_left, add_zero] at h
    rw [star_trivial]
    change 0 ≤ vecDot x (matVecMul K x)
    exact (doubledResponseJ_nonneg U a ((Real.sqrt s)⁻¹ • x, Real.sqrt s • (0 : Vec d))
      (Real.sqrt s • x, (Real.sqrt s)⁻¹ • (0 : Vec d))).trans h
  have hK := matrixNorm_le_trace_of_posSemidef K hpos
  have hunit (x : Vec d) : vecDot x (matVecMul K x) ≤ Matrix.trace K * vecNormSq x :=
    (vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef hpos x).trans
      (mul_le_mul_of_nonneg_right ((matrixNorm_eq_matrixOperatorNorm K).symm.trans_le hK)
        (Homogenization.vecNormSq_nonneg x))
  change normalizedBlockResponseMax Q F (scalarMatrix s) ≤ Matrix.trace K
  unfold normalizedBlockResponseMax
  refine csSup_le (normalizedBlockResponseValueSet_nonempty Q F (scalarMatrix s)) ?_
  rintro _ ⟨e, he, rfl⟩
  rw [ofFullBlockVec_constantFullBlockMatrixInvSqrt_scalarMatrix s₀.2,
    ofFullBlockVec_constantFullBlockMatrixSqrt_scalarMatrix s₀.2]
  let x : Vec d := fun i => e (.inl i)
  let y : Vec d := fun i => e (.inr i)
  have he' : vecNormSq x + vecNormSq y = 1 := by
    rw [← fullBlockVecNormSq_eq_add]
    exact he
  calc
    _ ≤ vecDot x (matVecMul K x) + vecDot y (matVecMul K y) :=
      finiteCutoff_responseTraceProbe U a s₀.2 x y
    _ ≤ Matrix.trace K * vecNormSq x + Matrix.trace K * vecNormSq y :=
      add_le_add (hunit x) (hunit y)
    _ = _ := by rw [← mul_add, he', mul_one]

end SpontaneousStochasticity.Defect
