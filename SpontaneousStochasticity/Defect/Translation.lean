module

public import SpontaneousStochasticity.Defect.Class
import Algsuperdiff.Section3.Provider.BadEvents.TranslationCovariance
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public
import Homogenization.Book.Ch04.Theorems.CoarseObservables

/-! # Exact translation of the finite-cutoff gauges -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube RegCoeffField originCube cubeSet translateSet
  triadicCubeShift translateReg coarseBlockMatrix_translateSet_eq_translateCoeffField
  translateCube descendantTranslationShift descendantsAtScale scale_eq_of_mem_descendantsAtScale
  scalarMatrix)
open Homogenization.Book.Ch02
open Homogenization.Book.Ch04 (triadicCoeffFamilyOfAELocallyUniformlyEllipticField
  AELocallyUniformlyEllipticField)
open Algsuperdiff.Section3.Provider.BadEvents (cubeSet_translateCube_descendantTranslationShift)

/-- Translating the coefficient and recentering the cube preserves both
gauges with every depth and the reference scalar held fixed. -/
theorem finiteCutoff_gauges_translate {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : RegCoeffField d) (ha : AELocallyUniformlyEllipticField a)
    (ht : AELocallyUniformlyEllipticField (translateReg (triadicCubeShift Q) a))
    (s : ℝ) (s₀ : {r : ℝ // 0 < r}) :
    let F := triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
    let G := triadicCoeffFamilyOfAELocallyUniformlyEllipticField (translateReg (triadicCubeShift Q) a) ht
    let Q₀ := originCube d Q.scale
    CoarseObservables.relativeCoarseEllipticity Q F s s₀ =
        CoarseObservables.relativeCoarseEllipticity Q₀ G s s₀ ∧
      HomogenizationErrorOnCube Q s .infinity (.finite 2) F (scalarMatrix s₀) =
        HomogenizationErrorOnCube Q₀ s .infinity (.finite 2) G (scalarMatrix s₀) := by
  intro F G Q₀
  have hQ : translateCube Q.index Q₀ = Q := by
    cases Q
    simp [Q₀, translateCube, originCube]
  have hblock (n : ℕ) (R : TriadicCube d) (hR : R ∈ descendantsAtScale Q₀ (Q₀.scale - (n : ℤ))) :
      coarseBlockMatrix (cubeDomain (translateCube (descendantTranslationShift n Q.index) R))
        (F.coeffOn (translateCube (descendantTranslationShift n Q.index) R)) =
        coarseBlockMatrix (cubeDomain R) (G.coeffOn R) := by
    let T := translateCube (descendantTranslationShift n Q.index) R
    have hscale : R.scale = Q.scale - (n : ℤ) := scale_eq_of_mem_descendantsAtScale hR
    have hset : cubeSet T = translateSet (triadicCubeShift Q) (cubeSet R) :=
      cubeSet_translateCube_descendantTranslationShift Q.index n hscale
    calc
      _ = Homogenization.coarseBlockMatrix (cubeSet T) a.toFun :=
        (Homogenization.Book.Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ha T).symm
      _ = Homogenization.coarseBlockMatrix (cubeSet R) (translateReg (triadicCubeShift Q) a).toFun := by
        rw [hset, coarseBlockMatrix_translateSet_eq_translateCoeffField]
        rfl
      _ = _ := Homogenization.Book.Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField ht R
  rw [← hQ]
  constructor
  · have hB (n : ℕ) (R : TriadicCube d) (hR : R ∈ descendantsAtScale Q₀ (Q₀.scale - (n : ℤ))) :
        coarseBMatrixNorm (translateCube (descendantTranslationShift n Q.index) R) F =
          coarseBMatrixNorm R G := by
      unfold coarseBMatrixNorm
      rw [← coarseBlockMatrix_upperLeft, ← coarseBlockMatrix_upperLeft, hblock n R hR]
    have hS (n : ℕ) (R : TriadicCube d) (hR : R ∈ descendantsAtScale Q₀ (Q₀.scale - (n : ℤ))) :
        coarseSigmaStarInvMatrixNorm (translateCube (descendantTranslationShift n Q.index) R) F =
          coarseSigmaStarInvMatrixNorm R G := by
      unfold coarseSigmaStarInvMatrixNorm
      rw [← coarseBlockMatrix_lowerRight, ← coarseBlockMatrix_lowerRight, hblock n R hR]
    unfold CoarseObservables.relativeCoarseEllipticity
    rw [LambdaSq_translateCube_of_coarseBMatrixNorm F G Q.index Q₀ s (.finite 1) hB,
      lambdaSq_translateCube_of_coarseSigmaStarInvMatrixNorm F G Q.index Q₀ s (.finite 1) hS]
  · apply HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    intro n R hR
    let T := translateCube (descendantTranslationShift n Q.index) R
    have hJ (p q : Homogenization.BlockVec d) :
        doubledResponseJ (cubeDomain T) (F.coeffOn T) p q =
          doubledResponseJ (cubeDomain R) (G.coeffOn R) p q := by
      rw [(blockCoarseMatrixTheory (cubeDomain T) (F.coeffOn T)).doubled_response_splitting,
        (blockCoarseMatrixTheory (cubeDomain R) (G.coeffOn R)).doubled_response_splitting,
        coarseStarredBlockMatrixInv_eq_blockReflect, coarseStarredBlockMatrixInv_eq_blockReflect,
        hblock n R hR]
    change normalizedBlockResponseMax T F (scalarMatrix s₀) =
      normalizedBlockResponseMax R G (scalarMatrix s₀)
    unfold normalizedBlockResponseMax normalizedBlockResponseValueSet
    simp_rw [hJ]

end SpontaneousStochasticity.Defect
