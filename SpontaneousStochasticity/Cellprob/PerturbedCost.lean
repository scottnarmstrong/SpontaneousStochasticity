module

public import SpontaneousStochasticity.Cellprob.UnitPullback
public import SpontaneousStochasticity.Cellprob.UpperShellCarrier
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
import SpontaneousStochasticity.Cellpair.Gauge
import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse

/-! # Identifying the centered cell cost with its rescaled perturbation -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open SpontaneousStochasticity.ABKHomogenization MeasureTheory

/-- A constant skew addition on a bounded cell is an admissible perturbation. -/
@[expose] noncomputable def cellConstantSkewPerturbation {d : ℕ}
    (U : Domain d) (c : Mat d) (hc : matTranspose c = -c) : LInfSkewMatrixFieldOn U :=
  ⟨⟨fun _ => c, fun i j => memLp_top_const (c i j)⟩,
    Filter.Eventually.of_forall fun _ => by
      ext i j
      change (c i j + c j i) / 2 = 0
      have h := congrFun (congrFun hc i) j
      change c j i = -c i j at h
      rw [h, add_neg_cancel, zero_div]⟩

/-- The pure-current block is unchanged by removing the constant gauge
and pulling back to the unit cube. The resulting coefficient is the
stationary cutoff plus the rescaled large-shell perturbation. -/
theorem centeredCellCost_eq_unitPerturbedCost {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (A : ABKModel d)
    (j : OmegaReg d gamma) (m : ℤ) :
    let Q := originCube d m
    let U₀ := cubeDomain (originCube d 0)
    let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
    let h := cellUpperShellUnitPerturbation (hg.2.trans_lt (by norm_num)) j m 0
    let a := Cellpair.anchoredCellCoeff hg j (cubeDomain Q) ⟨A.nu, A.nu_pos⟩ false
    matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) a) =
      matrixNorm (Book.Ch02.sigmaStarInvCoarse U₀
        (perturbCoeffOn U₀ (cellUnitCutoffCoeff A m omega) h.toLInfSkewMatrixFieldOn 1)) := by
  intro Q U₀ omega h a
  let c := anchoredStream hg j 0 - cutoff m omega 0
  have hc := (anchoredStream_sub_cutoff_sub_upperShellField hg j m (0 : Vec d)).1
  have hneg : matTranspose (-c) = -(-c) := by
    change Matrix.transpose (-c) = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hc
  let a' := perturbCoeffOn (cubeDomain Q) a
    (cellConstantSkewPerturbation (cubeDomain Q) (-c) hneg) 1
  have ha (x : Vec d) : a'.toCoeffField x = a.toCoeffField x + (-c) := by
    change a.toCoeffField x + (1 : ℝ) • (-c) = _
    rw [one_smul]
  have hcost := Cellpair.cellpair_sigmaStarInv_add_const_skew (a := a) (b := a') hneg ha
  let F := rootPointwiseCoeffFamily Q a'
  let G := F.dilate (-m)
  let b := G.coeffOn (originCube d 0)
  have he := rootPointwiseCoeffFamily_root_aeeq Q a'
  have hDil := TriadicCoeffFamily.isDilation_dilate (-m) F Q
  have hBlock := coarseBlockMatrix_dilate hDil
  change Book.Ch02.coarseBlockMatrix (cubeDomain (dilateCube (-m) Q))
      (G.coeffOn (dilateCube (-m) Q)) =
    Book.Ch02.coarseBlockMatrix (cubeDomain Q) (F.coeffOn Q) at hBlock
  have hQ : dilateCube (-m) Q = originCube d 0 := cellprob_dilate_originCube_to_unit d m
  rw [hQ, Book.Ch02.coarseBlockMatrix_eq_ofAEEq he] at hBlock
  have hblock := congrArg BlockMat.lowerRight hBlock
  simp only [Book.Ch02.coarseBlockMatrix_lowerRight] at hblock
  have hfield := hDil.coeff_ae_eq.trans (eventuallyEq_comp_undilate_of_ae_eq (-m) he)
  change (G.coeffOn (dilateCube (-m) Q)).toCoeffField =ᵐ[
      volumeMeasureOn (openCubeSet (dilateCube (-m) Q))] dilateCoeffField (-m) a'.toCoeffField
    at hfield
  rw [hQ] at hfield
  let b' := perturbCoeffOn U₀ (cellUnitCutoffCoeff A m omega) h.toLInfSkewMatrixFieldOn 1
  have hbb : CoeffOn.AEEq b b' := by
    change b.toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))] b'.toCoeffField
    filter_upwards [hfield, cellUnitCutoffCoeff_ae_eq A m omega] with x hx hx'
    have hpos : undilateVec (-m) x = (3 : ℝ) ^ m • x := by
      simp only [undilateVec, triadicDilationFactor, zpow_neg, inv_inv]
    change b.toCoeffField x = (cellUnitCutoffCoeff A m omega).toCoeffField x +
      (1 : ℝ) • h.toLInfSkewMatrixFieldOn.1.1 x
    rw [hx, hx', one_smul, cellUpperShellUnitPerturbation_apply, zero_add]
    change a'.toCoeffField (undilateVec (-m) x) = _
    rw [hpos, ha]
    dsimp only [a]
    simp only [Cellpair.anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    rw [(anchoredStream_sub_cutoff_sub_upperShellField hg j m (0 : Vec d)).2]
    change A.nu • (1 : Mat d) + (_ + _ + c) + -c = _
    abel
  rw [← hcost, ← hblock, Book.Ch02.sigmaStarInvCoarse_eq_ofAEEq hbb]

end SpontaneousStochasticity.Cellprob
