module

public import SpontaneousStochasticity.Cellpair.SubcellSum
public import SpontaneousStochasticity.Cellpair.DoubledDensity
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # The cell minimizer as a zero-trace corrector and a solenoidal current -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory

/-- The attained quadratic energy can be realized by a field with exact
representatives for its potential and current corrections. -/
theorem exists_cellpair_corrector_minimizer {d : ℕ} (Q : Homogenization.TriadicCube d)
    (a : CoeffOn (cubeDomain Q)) (P : BlockVec d) :
    ∃ (w : H10Function (openCubeSet Q)) (ξ : Vec d → Vec d),
      MemVectorL2 (openCubeSet Q) ξ ∧
        IsSolenoidalZeroNormalTraceOn (openCubeSet Q) ξ ∧
        let Y : DoubledField d := ⟨fun x => P.1 + w.toH1Function.grad x, fun x => P.2 + ξ x⟩
        blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix (cubeDomain Q) a) P) =
          Book.Ch02.average (cubeDomain Q)
            (doubledBlockPairingIntegrand (cubeDomain Q) a Y Y) := by
  let U := cubeDomain Q
  obtain ⟨X, hX, hE, _⟩ := exists_cellpair_minimum_quadratic U a P
  obtain ⟨w, hw⟩ := hX.1.2
  let ξ (x : Vec d) := X.flux x - P.2
  let Y : DoubledField d := ⟨fun x => P.1 + w.toH1Function.grad x, fun x => P.2 + ξ x⟩
  refine ⟨w, ξ, hX.2.1, hX.2.2, ?_⟩
  change _ = Book.Ch02.average U (doubledBlockPairingIntegrand U a Y Y)
  rw [hE]
  unfold Book.Ch02.average
  congr 1
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  have hp : Y.potential x = X.potential x := by
    change P.1 + w.toH1Function.grad x = X.potential x
    rw [← hx, add_comm, sub_add_cancel]
  have hq : Y.flux x = X.flux x := by
    change P.2 + (X.flux x - P.2) = X.flux x
    rw [add_comm, sub_add_cancel]
  change _ = blockVecDot (Y.eval x) (blockMatVecMul (blockMatrixField a x) (Y.eval x))
  simp only [DoubledField.eval, hp, hq]

/-- The affine slope plus the gradient correction and current correction has
small gradient projections at every depth with the stated subcell cost bound. -/
theorem integral_cellpair_corrector_projection_sq_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (n : ℕ) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    (w : H10Function (openCubeSet Q)) (P : BlockVec d) {ξ : Vec d → Vec d}
    (hξ : MemVectorL2 (openCubeSet Q) ξ)
    (hξ0 : IsSolenoidalZeroNormalTraceOn (openCubeSet Q) ξ) {B : ℝ}
    (hB : ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤ B) :
    let F (x : Vec d) := P.1 + w.toH1Function.grad x
    let Y : DoubledField d := ⟨F, fun x => P.2 + ξ x⟩
    (∫ x in openCubeSet Q, ‖HilbertVec.ofVec (cubeProjectionVec Q n F x)‖ ^ 2) ≤
      B * ∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
        (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Y Y x := by
  let U := cubeDomain Q
  have hU : IsSobolevRegularDomain (openCubeSet Q) :=
    U.isDomain.isSobolevRegularDomain
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    Domain.instIsFiniteMeasureVolumeMeasureOn U
  have hvol : (volume (openCubeSet Q)).toReal ≠ 0 := by
    rw [volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  let aff := H1Function.affineOnIsSobolevRegularDomain hU P.1
  let v := aff + w.toH1Function
  have hv : v.grad = fun x => P.1 + w.toH1Function.grad x := by
    funext x
    exact congrArg (fun z => z + w.toH1Function.grad x)
      (H1Function.affineOnIsSobolevRegularDomain_grad hU P.1 x)
  let j (x : Vec d) : Vec d := P.2 + ξ x
  have hconst : MemVectorL2 (openCubeSet Q) (fun _ => P.2) := memLp_const _
  have hj : MemVectorL2 (openCubeSet Q) j := hconst.add hξ
  have hj0 : IsSolenoidalOn (openCubeSet Q) j := isSolenoidalOn_add_of_memVectorL2
    hconst hξ (IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain hU hvol P.2)
    hξ0.isSolenoidalOn
  have h := integral_cellpair_projection_grad_sq_le hgamma k Q n ν reverse v hj hj0 hB
  simpa only [hv, j] using h

end SpontaneousStochasticity.Cellpair
