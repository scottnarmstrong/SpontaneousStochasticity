module

public import SpontaneousStochasticity.Defect.CubeObservables
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ContinuousMapZero

/-! # The single-cube defect is a restriction-local observable -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube FullBlockVec FullBlockMat BlockCoord cubeSet scalarMatrix
  toFullBlockMat ofFullBlockMat blockReflect ofFullBlockMat_toFullBlockMat dotProduct_toFullBlockVec
  toFullBlockVec_ofFullBlockVec toFullBlockVec_blockMatVecMul ofFullBlockVec)
open Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise Matrix

variable {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The doubly normalized response supremum has a restriction-local
representative, obtained by evaluating the compact unit-sphere maximum
on the local full coarse matrix. -/
theorem finiteCutoff_exists_local_defect (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) (s₀ : {r : ℝ // 0 < r}) :
    ∃ Y : ShellSequence d → ℝ,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet Q)) _ Y ∧
        (fun ω => normalizedBlockResponseMax Q (finiteRangeCoeffFamily hκ ν ω)
          (scalarMatrix s₀)) =ᵐ[P.toMeasure] Y := by
  obtain ⟨B, hB, he⟩ := finiteCutoff_exists_local_block hκ ν Q
  let S := {e : FullBlockVec d | fullBlockVecNormSq e = 1}
  have hCompact : IsCompact S := by
    apply (isCompact_closedBall (0 : FullBlockVec d) 1).of_isClosed_subset
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2))
        continuous_const
    · intro e he
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hh := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : BlockCoord d => e j ^ 2) (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
      rw [show (∑ j : BlockCoord d, e j ^ 2) = 1 from he] at hh
      rw [Real.norm_eq_abs]
      exact le_of_sq_le_sq (by simpa only [sq_abs, one_pow] using hh) (by norm_num)
  let : CompactSpace S := isCompact_iff_compactSpace.1 hCompact
  let a₀ := scalarMatrix (d := d) s₀
  let h (z : FullBlockMat d × S) : ℝ :=
    let p := (constantFullBlockMatrixInvSqrt a₀).mulVec z.2.1
    let q := (constantFullBlockMatrixSqrt a₀).mulVec z.2.1
    let R := toFullBlockMat (blockReflect (ofFullBlockMat z.1))
    max 0 ((1 / 2 : ℝ) * (p ⬝ᵥ z.1.mulVec p) + (1 / 2 : ℝ) * (q ⬝ᵥ R.mulVec q) - p ⬝ᵥ q)
  have hc : Continuous h := by
    have hreflect (i j : BlockCoord d) : Continuous (fun z : FullBlockMat d × S =>
        toFullBlockMat (blockReflect (ofFullBlockMat z.1)) i j) := by
      cases i with
      | inl i =>
        cases j with
        | inl j => exact (continuous_apply (Sum.inr j : BlockCoord d)).comp ((continuous_apply (Sum.inr i : BlockCoord d)).comp continuous_fst)
        | inr j => exact (continuous_apply (Sum.inl j : BlockCoord d)).comp ((continuous_apply (Sum.inr i : BlockCoord d)).comp continuous_fst)
      | inr i =>
        cases j with
        | inl j => exact (continuous_apply (Sum.inr j : BlockCoord d)).comp ((continuous_apply (Sum.inl i : BlockCoord d)).comp continuous_fst)
        | inr j => exact (continuous_apply (Sum.inl j : BlockCoord d)).comp ((continuous_apply (Sum.inl i : BlockCoord d)).comp continuous_fst)
    let N := constantFullBlockMatrixInvSqrt a₀
    let V := constantFullBlockMatrixSqrt a₀
    have ha (i j : BlockCoord d) : Continuous (fun z : FullBlockMat d × S => z.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have he (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × S => z.2.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hp (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × S => N.mulVec z.2.1 i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (he j))
    have hq (i : BlockCoord d) : Continuous (fun z : FullBlockMat d × S => V.mulVec z.2.1 i) := by
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (he j))
    have hP : Continuous (fun z : FullBlockMat d × S =>
        N.mulVec z.2.1 ⬝ᵥ z.1.mulVec (N.mulVec z.2.1)) := by
      unfold dotProduct
      refine continuous_finsetSum _ (fun i _ => (hp i).mul ?_)
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => (ha i j).mul (hp j))
    have hQ : Continuous (fun z : FullBlockMat d × S =>
        V.mulVec z.2.1 ⬝ᵥ (toFullBlockMat (blockReflect (ofFullBlockMat z.1))).mulVec (V.mulVec z.2.1)) := by
      unfold dotProduct
      refine continuous_finsetSum _ (fun i _ => (hq i).mul ?_)
      unfold Matrix.mulVec dotProduct
      exact continuous_finsetSum _ (fun j _ => (hreflect i j).mul (hq j))
    have hPQ : Continuous (fun z : FullBlockMat d × S => N.mulVec z.2.1 ⬝ᵥ V.mulVec z.2.1) :=
      continuous_finsetSum _ (fun i _ => (hp i).mul (hq i))
    exact continuous_const.max ((hP.const_mul _ |>.add (hQ.const_mul _)).sub hPQ)
  let H : C(FullBlockMat d × S, ℝ) := ⟨h, hc⟩
  let G (A : FullBlockMat d) := ‖H.curry A‖
  have hG : Continuous G := H.curry.continuous.norm
  refine ⟨fun ω => G (B ω), hG.measurable.comp hB, ?_⟩
  filter_upwards [he] with ω hω
  let F := finiteRangeCoeffFamily hκ ν ω
  let U := cubeDomain Q
  let A := F.coeffOn Q
  change normalizedBlockResponseMax Q F a₀ = G (B ω)
  rw [← hω]
  unfold G
  rw [ContinuousMap.norm_eq_iSup_norm]
  unfold normalizedBlockResponseMax
  change sSup _ = sSup (Set.range (fun e : S =>
    ‖H.curry (toFullBlockMat (coarseBlockMatrix U A)) e‖))
  have hval (e : S) :
      ‖H.curry (toFullBlockMat (coarseBlockMatrix U A)) e‖ =
        doubledResponseJ U A
          (ofFullBlockVec ((constantFullBlockMatrixInvSqrt a₀).mulVec e.1))
          (ofFullBlockVec ((constantFullBlockMatrixSqrt a₀).mulVec e.1)) := by
    dsimp [H, h]
    rw [(blockCoarseMatrixTheory U A).doubled_response_splitting,
      coarseStarredBlockMatrixInv_eq_blockReflect, ofFullBlockMat_toFullBlockMat]
    simp only [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec]
    have hn := doubledResponseJ_nonneg U A
      (ofFullBlockVec ((constantFullBlockMatrixInvSqrt a₀).mulVec e.1))
      (ofFullBlockVec ((constantFullBlockMatrixSqrt a₀).mulVec e.1))
    rw [(blockCoarseMatrixTheory U A).doubled_response_splitting,
      coarseStarredBlockMatrixInv_eq_blockReflect] at hn
    simp only [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec] at hn
    rw [max_eq_right hn, abs_of_nonneg hn]
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, hval ⟨e, he⟩⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.1, e.2, hval e⟩

end SpontaneousStochasticity.Defect
