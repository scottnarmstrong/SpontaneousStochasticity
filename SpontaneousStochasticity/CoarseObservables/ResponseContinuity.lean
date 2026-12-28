module

public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
import Mathlib.Topology.ContinuousMap.Compact

/-! # Continuity of the unit-vector response maximum -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat TriadicCube BlockCoord FullBlockVec FullBlockMat)
open Homogenization (toFullBlockVec ofFullBlockVec toFullBlockMat ofFullBlockMat blockReflect
  ofFullBlockMat_toFullBlockMat)
open Homogenization (dotProduct_toFullBlockVec toFullBlockVec_ofFullBlockVec toFullBlockVec_blockMatVecMul)
open Homogenization.Book.Ch02

variable {d : ℕ}

private theorem fullBlockSphere_compact :
    IsCompact {e : FullBlockVec d | fullBlockVecNormSq e = 1} := by
  apply (isCompact_closedBall (0 : FullBlockVec d) 1).of_isClosed_subset ?_ ?_
  · apply isClosed_eq ?_ continuous_const
    unfold fullBlockVecNormSq
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  · intro e he
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : BlockCoord d => e j ^ 2) (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
    rw [show (∑ j : BlockCoord d, e j ^ 2) = 1 from he] at hh
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by nlinarith only [hh], by nlinarith only [hh]⟩

private theorem cutoff_continuous_normResponse [NeZero d] (Q : TriadicCube d)
    (a₀ : Mat d) :
    ∃ G : FullBlockMat d → ℝ, Continuous G ∧
      ∀ a : TriadicCoeffFamily d,
        G (toFullBlockMat (coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q))) =
          normalizedBlockResponseMax Q a a₀ := by
  let D := {e : FullBlockVec d | fullBlockVecNormSq e = 1}
  let : CompactSpace D := isCompact_iff_compactSpace.1 fullBlockSphere_compact
  let N := constantFullBlockMatrixInvSqrt a₀
  let S := constantFullBlockMatrixSqrt a₀
  let F : FullBlockMat d × D → ℝ := fun (A, e) =>
    let p := N.mulVec e.1
    let q := S.mulVec e.1
    max 0 ((1 / 2 : ℝ) * (p ⬝ᵥ A.mulVec p) +
      (1 / 2 : ℝ) * (q ⬝ᵥ (toFullBlockMat (blockReflect (ofFullBlockMat A))).mulVec q) -
      p ⬝ᵥ q)
  have hc : Continuous F := by
    have hrow (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × D => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    have ha (i j : BlockCoord d) : Continuous (fun z : FullBlockMat d × D => z.1 i j) :=
      (continuous_apply j).comp (hrow i)
    have hs (i j : BlockCoord d) : Continuous (fun z : FullBlockMat d × D =>
        toFullBlockMat (blockReflect (ofFullBlockMat z.1)) i j) := by
      cases i with
      | inl i =>
        cases j with
        | inl j => exact ha (Sum.inr i) (Sum.inr j)
        | inr j => exact ha (Sum.inr i) (Sum.inl j)
      | inr i =>
        cases j with
        | inl j => exact ha (Sum.inl i) (Sum.inr j)
        | inr j => exact ha (Sum.inl i) (Sum.inl j)
    have he (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × D => z.2.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hp (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × D => N.mulVec z.2.1 i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (he j)
    have hq (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × D => S.mulVec z.2.1 i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (he j)
    have hP : Continuous (fun z : FullBlockMat d × D =>
        N.mulVec z.2.1 ⬝ᵥ z.1.mulVec (N.mulVec z.2.1)) := by
      unfold dotProduct
      refine continuous_finsetSum _ fun i _ => (hp i).mul ?_
      unfold Matrix.mulVec
      exact continuous_finsetSum _ fun j _ => (ha i j).mul (hp j)
    have hQ : Continuous (fun z : FullBlockMat d × D => S.mulVec z.2.1 ⬝ᵥ
        (toFullBlockMat (blockReflect (ofFullBlockMat z.1))).mulVec (S.mulVec z.2.1)) := by
      unfold dotProduct
      refine continuous_finsetSum _ fun i _ => (hq i).mul ?_
      unfold Matrix.mulVec
      exact continuous_finsetSum _ fun j _ => (hs i j).mul (hq j)
    have hPQ : Continuous (fun z : FullBlockMat d × D => N.mulVec z.2.1 ⬝ᵥ S.mulVec z.2.1) :=
      continuous_finsetSum _ fun i _ => (hp i).mul (hq i)
    exact continuous_const.max ((hP.const_mul _ |>.add (hQ.const_mul _)).sub hPQ)
  let F' : C(FullBlockMat d × D, ℝ) := ⟨F, hc⟩
  refine ⟨fun A => ‖F'.curry A‖, F'.curry.continuous.norm, ?_⟩
  intro a
  change ‖F'.curry (toFullBlockMat (coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q)))‖ = _
  rw [ContinuousMap.norm_eq_iSup_norm]
  unfold normalizedBlockResponseMax
  change sSup (Set.range (fun e : D =>
    ‖F'.curry (toFullBlockMat (coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q))) e‖)) = _
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.1, e.2, ?_⟩
    dsimp [F', F, N, S]
    rw [(blockCoarseMatrixTheory (cubeDomain Q) (a.coeffOn Q)).doubled_response_splitting,
      coarseStarredBlockMatrixInv_eq_blockReflect, ofFullBlockMat_toFullBlockMat]
    simp only [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec]
    have hn := doubledResponseJ_nonneg (cubeDomain Q) (a.coeffOn Q)
      (ofFullBlockVec (N.mulVec e.1)) (ofFullBlockVec (S.mulVec e.1))
    rw [(blockCoarseMatrixTheory (cubeDomain Q) (a.coeffOn Q)).doubled_response_splitting,
      coarseStarredBlockMatrixInv_eq_blockReflect] at hn
    simp only [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec] at hn
    rw [max_eq_right hn, abs_of_nonneg hn]
  · rintro ⟨e, he, rfl⟩
    let e' : D := ⟨e, he⟩
    refine ⟨e', ?_⟩
    dsimp [F', F, N, S, e']
    have hn := doubledResponseJ_nonneg (cubeDomain Q) (a.coeffOn Q)
      (ofFullBlockVec (N.mulVec e)) (ofFullBlockVec (S.mulVec e))
    rw [(blockCoarseMatrixTheory (cubeDomain Q) (a.coeffOn Q)).doubled_response_splitting,
      coarseStarredBlockMatrixInv_eq_blockReflect] at hn ⊢
    simp only [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec,
      ofFullBlockMat_toFullBlockMat] at hn ⊢
    rw [max_eq_right hn, abs_of_nonneg hn]

/-- At each cube the unit-sphere maximum is continuous in the coarse matrix. -/
theorem continuousOn_cutoff_normalized_response_of_matrix {X : Type*} [TopologicalSpace X]
    [NeZero d] {W : Set X} (Q : TriadicCube d) (a₀ : Mat d)
    (a : X → TriadicCoeffFamily d)
    (ha : ContinuousOn (fun x => toFullBlockMat
      (coarseBlockMatrix (cubeDomain Q) ((a x).coeffOn Q))) W) :
    ContinuousOn (fun x => normalizedBlockResponseMax Q (a x) a₀) W := by
  obtain ⟨G, hG, he⟩ := cutoff_continuous_normResponse Q a₀
  exact (hG.comp_continuousOn ha).congr fun x _ => (he (a x)).symm

end SpontaneousStochasticity.CoarseObservables
