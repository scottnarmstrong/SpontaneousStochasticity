module

public import SpontaneousStochasticity.Cellprob.Factors
public import Mathlib.Analysis.Matrix.MeasurableSpace
import SpontaneousStochasticity.CoarseObservables.Annealed
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.Viscous.Assembly.Stream
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliScaleZeroRHS
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Homogenization.CoarseGraining.CoarseBounds.AeBridge

/-! # Measurability of anchored-stream cell matrices -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

private noncomputable def closureRetraction {d : ℕ} (Q : Homogenization.TriadicCube d)
    (x : Vec d) : closure (openCubeSet Q) := by
  classical
  exact if hx : x ∈ closure (openCubeSet Q) then ⟨x, hx⟩
    else ⟨cubeCenter Q, subset_closure (Book.Ch03.cubeCenter_mem_openCubeSet Q)⟩

private theorem closureRetraction_measurable {d : ℕ} (Q : Homogenization.TriadicCube d) :
    Measurable (closureRetraction Q) := by
  classical
  let f (x : Vec d) := if x ∈ closure (openCubeSet Q) then x else cubeCenter Q
  have hf : Measurable f := measurable_id.ite isClosed_closure.measurableSet measurable_const
  have h (x : Vec d) : f x ∈ closure (openCubeSet Q) := by
    by_cases hx : x ∈ closure (openCubeSet Q)
    · simpa only [f, ite_eq_left hx] using hx
    · simpa only [f, ite_eq_right hx] using subset_closure (Book.Ch03.cubeCenter_mem_openCubeSet Q)
  have he : Set.codRestrict f _ h = closureRetraction Q := by
    funext x
    apply Subtype.ext
    by_cases hx : x ∈ closure (openCubeSet Q)
    · simp only [Set.codRestrict, f, closureRetraction, ite_eq_left hx, dite_eq_left hx]
    · simp only [Set.codRestrict, f, closureRetraction, ite_eq_right hx, dite_eq_right hx]
  rw [← he]
  exact hf.codRestrict h

/-- Restrict a continuous matrix field on the closed cell to its
Lebesgue-a.e. class on the open cell. -/
noncomputable def cellLpFromCompact {d : ℕ} (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))] [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))] :
    C(closure (openCubeSet Q), Mat d) →L[ℝ] Lp (Mat d) ∞ (volumeMeasureOn (openCubeSet Q)) := by
  let mu := volumeMeasureOn (openCubeSet Q)
  let f := closureRetraction Q
  let h : MeasurePreserving f mu (Measure.map f mu) := ⟨closureRetraction_measurable Q, rfl⟩
  exact (Lp.compMeasurePreservingₗᵢ ℝ f h).toContinuousLinearMap.comp
    (ContinuousMap.toLp ∞ (Measure.map f mu) ℝ)

private theorem cellLpFromCompact_ae_eq {d : ℕ} (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))] [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (u : C(closure (openCubeSet Q), Mat d)) :
    cellLpFromCompact Q u =ᵐ[volumeMeasureOn (openCubeSet Q)] fun x => u (closureRetraction Q x) := by
  let mu := volumeMeasureOn (openCubeSet Q)
  let f := closureRetraction Q
  let h : MeasurePreserving f mu (Measure.map f mu) := ⟨closureRetraction_measurable Q, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp ∞ (Measure.map f mu) ℝ u) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (Measure.map f mu) u))

/-- The restriction map agrees almost everywhere with any global field
whose restriction is the supplied continuous field. -/
theorem cellLpFromCompact_ae_eq_on {d : ℕ} (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))] [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (u : C(closure (openCubeSet Q), Mat d)) (f : Vec d → Mat d)
    (hu : ∀ x : closure (openCubeSet Q), u x = f x.1) :
    cellLpFromCompact Q u =ᵐ[volumeMeasureOn (openCubeSet Q)] f := by
  filter_upwards [cellLpFromCompact_ae_eq Q u, ae_restrict_mem (measurableSet_openCubeSet Q)]
    with x hx hU
  have hc : (closureRetraction Q x).1 = x := by
    classical
    have hh : x ∈ closure (openCubeSet Q) := subset_closure hU
    simp only [closureRetraction, dite_eq_left hh]
  rw [hx, hu, hc]

private theorem book_coarse_eq {d : ℕ} (U : Domain d) (a : CoeffOn U) :
    Book.Ch02.coarseBlockMatrix U a =
      Homogenization.coarseBlockMatrix (U : Set (Vec d)) a.toCoeffField := by
  apply eq_coarseBlockMatrix_of_isCoarseBlockMatrix
  refine ⟨Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix U a, fun P => ?_⟩
  rw [← Book.Ch02.doubledMu_eq_Mu]
  exact (Book.Ch02.doubledMuTheory U a).mu_quadratic P

/-- All entries of a cell's coarse matrix are measurable in the regular sample
for either sign and each fixed positive viscosity. -/
theorem measurable_cellCoarseFullBlock {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) (reverse : Bool) :
    Measurable (fun j : OmegaReg d gamma => toFullBlockMat (Book.Ch02.coarseBlockMatrix
      (cubeDomain Q) (Cellpair.anchoredCellCoeff hg j (cubeDomain Q) nu reverse))) := by
  let U := openCubeSet Q
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let k (j : OmegaReg d gamma) : C(closure U, Mat d) :=
    if reverse then -Viscous.anchoredStreamRestrict hg (closure U) j
    else Viscous.anchoredStreamRestrict hg (closure U) j
  have hk : Measurable k := by
    have hm := Viscous.measurable_anchoredStreamRestrict hg (closure U)
      (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
    cases reverse
    · exact hm
    · exact hm.neg
  have hke (j : OmegaReg d gamma) (x : closure U) :
      k j x = if reverse then -anchoredStream hg j x else anchoredStream hg j x := by
    cases reverse <;> rfl
  let : MeasurableSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := borel _
  let : BorelSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := ⟨rfl⟩
  let f (j : OmegaReg d gamma) := cellLpFromCompact Q (k j)
  have hf : Measurable f := (cellLpFromCompact Q).continuous.measurable.comp hk
  have hfe (j : OmegaReg d gamma) :
      f j =ᵐ[volumeMeasureOn U]
        (fun x => if reverse then -anchoredStream hg j x else anchoredStream hg j x) := by
    exact cellLpFromCompact_ae_eq_on Q (k j) _ (hke j)

  let S := {k : Lp (Mat d) ∞ (volumeMeasureOn U) |
    ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x}
  have hfS (j : OmegaReg d gamma) : f j ∈ S := by
    filter_upwards [hfe j] with x hx
    rw [hx]
    cases reverse
    · exact Viscous.anchoredStream_skew hg j x
    · change Matrix.transpose (-anchoredStream hg j x) = -(-anchoredStream hg j x)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (Viscous.anchoredStream_skew hg j x)
  have hvol : (volume U).toReal ≠ 0 := by
    change (volume (openCubeSet Q)).toReal ≠ 0
    rw [volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  let F (k : S) := toFullBlockMat
    (Homogenization.coarseBlockMatrix U (fun x => nu.1 • (1 : Mat d) + k.1 x))
  have hcont : Continuous F :=
    (CoarseObservables.cutoff_coarseMatrix_continuousOn_skew U
      (measurableSet_openCubeSet Q) hvol nu.1 nu.2).comp_continuous
        continuous_subtype_val (fun k : S => k.2)
  have he : F ∘ Set.codRestrict f S hfS =
      (fun j => toFullBlockMat (Book.Ch02.coarseBlockMatrix
        (cubeDomain Q) (Cellpair.anchoredCellCoeff hg j (cubeDomain Q) nu reverse))) := by
    funext j
    rw [book_coarse_eq, cubeDomain_coe]
    change F ⟨f j, hfS j⟩ = _
    apply congrArg toFullBlockMat
    apply coarseBlockMatrix_congr_of_ae_eq
    filter_upwards [hfe j] with x hx
    rw [Cellpair.anchoredCellCoeff_apply, hx]
  rw [← he]
  exact hcont.measurable.comp (hf.codRestrict hfS)

end SpontaneousStochasticity.Cellprob
