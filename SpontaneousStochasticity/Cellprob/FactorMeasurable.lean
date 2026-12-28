module

public import SpontaneousStochasticity.Cellprob.CoefficientMeasurable
import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of the cell factors at fixed viscosity -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private noncomputable def fullBlockCLMLinear (d : ℕ) :
    FullBlockMat d →ₗ[ℝ] (HilbertBlockVec d →L[ℝ] HilbertBlockVec d) where
  toFun A := HilbertBlockVec.applyBlockMat (ofFullBlockMat A)
  map_add' A B := by
    ext1 X
    let e := HilbertBlockVec.linearEquivBlockVec d
    apply e.injective
    simp only [add_apply, map_add, HilbertBlockVec.applyBlockMat_apply]
    change blockMatVecMul (ofFullBlockMat (A + B)) X.toBlockVec =
      blockMatVecMul (ofFullBlockMat A) X.toBlockVec + blockMatVecMul (ofFullBlockMat B) X.toBlockVec
    ext i <;> simp only [blockMatVecMul, ofFullBlockMat, Matrix.add_apply, Prod.fst_add,
      Prod.snd_add, Pi.add_apply] <;> simp only [matVecMul, add_mul,
        Finset.sum_add_distrib] <;> abel
  map_smul' t A := by
    ext1 X
    let e := HilbertBlockVec.linearEquivBlockVec d
    apply e.injective
    simp only [smul_apply, RingHom.id_apply, map_smul,
      HilbertBlockVec.applyBlockMat_apply]
    change blockMatVecMul (ofFullBlockMat (t • A)) X.toBlockVec =
      t • blockMatVecMul (ofFullBlockMat A) X.toBlockVec
    ext i
    · change (matVecMul (ofFullBlockMat (t • A)).upperLeft X.toBlockVec.1 +
          matVecMul (ofFullBlockMat (t • A)).upperRight X.toBlockVec.2) i =
        t * (matVecMul (ofFullBlockMat A).upperLeft X.toBlockVec.1 +
          matVecMul (ofFullBlockMat A).upperRight X.toBlockVec.2) i
      simp only [ofFullBlockMat, Pi.add_apply, matVecMul, Matrix.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]
    · change (matVecMul (ofFullBlockMat (t • A)).lowerLeft X.toBlockVec.1 +
          matVecMul (ofFullBlockMat (t • A)).lowerRight X.toBlockVec.2) i =
        t * (matVecMul (ofFullBlockMat A).lowerLeft X.toBlockVec.1 +
          matVecMul (ofFullBlockMat A).lowerRight X.toBlockVec.2) i
      simp only [ofFullBlockMat, Pi.add_apply, matVecMul, Matrix.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]

private theorem continuous_fullBlockCLMNorm (d : ℕ) :
    Continuous (fun A : FullBlockMat d => ‖HilbertBlockVec.applyBlockMat (ofFullBlockMat A)‖) :=
  (fullBlockCLMLinear d).continuous_of_finiteDimensional.norm

private theorem continuous_matrixNorm (d : ℕ) : Continuous (matrixNorm (d := d)) :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    |>.continuous_of_finiteDimensional |>.norm

/-- The gauge average is measurable on the regular sample space. -/
theorem measurable_cellGauge {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d) :
    Measurable (fun j : OmegaReg d gamma => cellGauge hg j Q) := by
  have hcut : Measurable (Gauge.cutoffSampleOfOmegaReg (d := d) hg.1) :=
    measurable_subtype_coe.subtype_mk
  apply Measurable.of_eval_matrix
  intro i k
  let G (j : OmegaReg d gamma) (x : Vec d) :=
    cutoff Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j) x i k
  have hG : Measurable (fun p : OmegaReg d gamma × Vec d => G p.1 p.2) := by
    have hm := measurable_uncurry_of_continuous_of_measurable
      (u := fun x j => G j x)
      (fun j => continuous_cutoff_entry Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j) i k)
      (fun x => (measurable_cutoff_apply_entry Q.scale x i k).comp hcut)
    exact hm.comp measurable_swap
  have hs := (Resolvent.killed_anchoredStream_measurable (d := d) hg).eval_matrix (i := i) (j := k)
  have hi := (hs.sub hG).stronglyMeasurable.integral_prod_right'
    (ν := volumeMeasureOn ((cubeDomain Q : Domain d) : Set (Vec d)))
  exact hi.measurable.const_mul _

/-- The norm of one full matrix, in the Euclidean doubled carrier, is measurable. -/
theorem measurable_cellCoarseNorm {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) (reverse : Bool) :
    Measurable (fun j : OmegaReg d gamma =>
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain Q)
        (Cellpair.anchoredCellCoeff hg j (cubeDomain Q) nu reverse))‖) := by
  simpa only [Function.comp_def, ofFullBlockMat_toFullBlockMat] using
    (continuous_fullBlockCLMNorm d).measurable.comp (measurable_cellCoarseFullBlock hg Q nu reverse)

/-- The pure-current cost of one cell is measurable at each fixed viscosity. -/
theorem measurable_cellCost {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) (reverse : Bool) :
    Measurable (fun j : OmegaReg d gamma =>
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q)
        (Cellpair.anchoredCellCoeff hg j (cubeDomain Q) nu reverse))) := by
  apply (continuous_matrixNorm d).measurable.comp
  apply Measurable.of_eval_matrix
  intro i k
  simpa only [toFullBlockMat, Book.Ch02.coarseBlockMatrix_lowerRight] using
    (measurable_cellCoarseFullBlock hg Q nu reverse).eval_matrix
      (i := Sum.inr i) (j := Sum.inr k)

/-- The full factor is a countable supremum of measurable matrix norms. -/
theorem measurable_cellMatrixFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) :
    Measurable (fun j : OmegaReg d gamma => cellMatrixFactor hg j Q nu) :=
  Measurable.iSup fun reverse => Measurable.iSup fun D : CellIndex Q =>
    ENNReal.measurable_ofReal.comp ((measurable_cellCoarseNorm hg D.2.1 nu reverse).const_mul _)

/-- The cost factor is measurable for every exponent increment. -/
theorem measurable_cellCostFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) (eta : ℝ) :
    Measurable (fun j : OmegaReg d gamma => cellCostFactor hg j Q nu eta) :=
  measurable_const.sup (Measurable.iSup fun D : CellIndex Q => Measurable.iSup fun reverse =>
    ENNReal.measurable_ofReal.comp ((measurable_cellCost hg D.2.1 nu reverse).const_mul _))

/-- The common factor of interval `i` is measurable. -/
theorem measurable_cellDyadicFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d) (i : ℕ) :
    Measurable (fun j : OmegaReg d gamma => cellDyadicFactor hg j Q i) := by
  have hG := (continuous_matrixNorm d).measurable.comp (measurable_cellGauge hg Q)
  exact ((((measurable_const.add hG).pow_const (2 : ℕ)).ennreal_ofReal.add
    (measurable_cellMatrixFactor hg Q _)).add (measurable_cellCostFactor hg Q _ _)).const_mul _

end SpontaneousStochasticity.Cellprob
