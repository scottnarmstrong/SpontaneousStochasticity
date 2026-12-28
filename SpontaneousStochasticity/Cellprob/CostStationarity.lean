module

public import SpontaneousStochasticity.Cellprob.PerturbedCost
public import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Cellpair.Gauge
import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.CoarseGraining.Translation

/-! # The cell cost at an arbitrary center and its stationary law -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory

private theorem openCube_eq_translate_origin {d : ℕ} (z : Vec d) (j : ℤ) :
    openCube z ((3 : ℝ) ^ j) = translateSet z (openCubeSet (originCube d j)) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_openCubeSet_originCube_iff]
  change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - (3 : ℝ) ^ j / 2) (z i + (3 : ℝ) ^ j / 2)) ↔ _
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo, Pi.sub_apply]
  constructor <;> intro hx i <;> obtain ⟨hl, hu⟩ := hx i <;>
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem cellprob_book_coarse_eq {d : ℕ} (U : Domain d) (a : CoeffOn U) :
    Book.Ch02.coarseBlockMatrix U a =
      Homogenization.coarseBlockMatrix (U : Set (Vec d)) a.toCoeffField := by
  apply eq_coarseBlockMatrix_of_isCoarseBlockMatrix
  refine ⟨Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix U a, fun P => ?_⟩
  rw [← Book.Ch02.doubledMu_eq_Mu]
  exact (Book.Ch02.doubledMuTheory U a).mu_quadratic P

/-- The pure-current block norm on the cube of side `3^m` about any real
center. The coefficient uses the anchored stream. -/
@[expose] noncomputable def cellCostAt {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (m : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}) : ℝ :=
  matrixNorm (Homogenization.coarseBlockMatrix (openCube z ((3 : ℝ) ^ m))
    (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x)).lowerRight

/-- Translate the sample before reading the cost at the origin. The change
in the anchor adds a constant skew matrix and leaves the cost invariant. -/
theorem cellCostAt_eq_translatedSample {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (m : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}) :
    let U := cubeDomain (originCube d m)
    cellCostAt hg j m z nu =
      matrixNorm (Book.Ch02.sigmaStarInvCoarse U
        (Cellpair.anchoredCellCoeff hg (Gauge.translateOmegaReg z j) U nu false)) := by
  intro U
  let c : Mat d := ∑' n : ℕ, (j.1 ((n : ℤ) + 1) z - j.1 ((n : ℤ) + 1) 0)
  obtain ⟨hc, ht⟩ := Gauge.anchoredStream_translate_omegaReg hg j z
  let a := Cellpair.anchoredCellCoeff hg (Gauge.translateOmegaReg z j) U nu false
  let b := Algsuperdiff.Frozen.Section24.perturbCoeffOn U a
    (cellConstantSkewPerturbation U c hc) 1
  have hb (x : Vec d) : b.toCoeffField x = a.toCoeffField x + c := by
    change a.toCoeffField x + (1 : ℝ) • c = _
    rw [one_smul]
  have ha (x : Vec d) : b.toCoeffField x =
      nu.1 • (1 : Mat d) + anchoredStream hg j (x + z) := by
    rw [hb]
    simp only [a, Cellpair.anchoredCellCoeff_apply, Bool.false_eq_true, ite_false, ht]
    abel
  rw [cellCostAt, openCube_eq_translate_origin,
    coarseBlockMatrix_translateSet_eq_translateCoeffField]
  have he : translateCoeffField z (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x) =
      b.toCoeffField := funext (fun x => (ha x).symm)
  rw [he]
  change matrixNorm (Homogenization.coarseBlockMatrix (U : Set (Vec d)) b.toCoeffField).lowerRight = _
  rw [← cellprob_book_coarse_eq U b, Book.Ch02.coarseBlockMatrix_lowerRight]
  exact congrArg matrixNorm (Cellpair.cellpair_sigmaStarInv_add_const_skew hc hb)

/-- Cost measurability on every translated cell. -/
theorem measurable_cellCostAt {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}) :
    Measurable (fun j : OmegaReg d gamma => cellCostAt hg j m z nu) := by
  simp_rw [cellCostAt_eq_translatedSample]
  exact (measurable_cellCost hg (originCube d m) nu false).comp
    (cellprob_measurePreserving_translateOmegaReg P hP z).measurable

/-- Reversal is represented by the adjoint cell coefficient. -/
theorem cellCostAt_eq_signed_cellCost {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (D : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (reverse : Bool) :
    let k := if reverse then Gauge.negateOmegaReg j else j
    let U := cubeDomain D
    cellCostAt hg k D.scale (cubeCenter D) nu =
      matrixNorm (Book.Ch02.sigmaStarInvCoarse U (Cellpair.anchoredCellCoeff hg j U nu reverse)) := by
  intro k U
  have hD : openCube (cubeCenter D) ((3 : ℝ) ^ D.scale) = openCubeSet D := by
    rw [openCube_eq_translate_origin, openCubeSet_eq_translateSet_originCube_of_triadicCube D]
    rfl
  rw [cellCostAt, hD]
  let a := Cellpair.anchoredCellCoeff hg j U nu reverse
  have he : (fun x => nu.1 • (1 : Mat d) + anchoredStream hg k x) = a.toCoeffField := by
    funext x
    simp only [a, Cellpair.anchoredCellCoeff_apply]
    cases reverse
    · rfl
    · exact congrArg (nu.1 • (1 : Mat d) + ·) (Gauge.anchoredStream_negate_omegaReg hg j x)
  rw [he]
  change matrixNorm (Homogenization.coarseBlockMatrix (U : Set (Vec d)) a.toCoeffField).lowerRight = _
  rw [← cellprob_book_coarse_eq U a, Book.Ch02.coarseBlockMatrix_lowerRight]

end SpontaneousStochasticity.Cellprob
