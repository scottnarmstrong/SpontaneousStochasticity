module

public import SpontaneousStochasticity.Grad.AnnealedScalars
public import SpontaneousStochasticity.Grad.AnnealedTranslation
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import Homogenization.Book.Ch04.Theorems.AnnealedSubadditivity.BlockLoewner
import Algsuperdiff.Section3.Provider.Base.CGBoundSpecialization

/-! # The expected quadratic response

The nonequal loadings are kept independent in the quadratic identity.
Using two pure loadings recovers monotonicity of each scalar block; using
the same direction in both loadings yields the mean defect.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Homogenization.Book.Ch04 MeasureTheory
open Algsuperdiff.Section3.Provider.Base (vecDot_matVecMul_smul_one)

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem shell_expectedResponse_quadratic (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) (p q : Vec d) :
    let μ := shellSkewCoeffLaw P ν hκ
    2 * expectedResponseJCubeSet μ (originCube d n) p q =
      shellAnnealedB μ n * vecNormSq p + shellAnnealedInverseStar μ n * vecNormSq q - 2 * vecDot p q := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  obtain ⟨hB, hS, hK⟩ := shell_annealed_scalar_blocks hP hκ ν hν n
  have hL : (annealedBlockMatrix μ (cubeSet (originCube d n))).lowerLeft = 0 := by
    have h := congrArg Neg.neg hK
    simpa only [annealedSigmaStarInvKappaMeanAtScale, annealedSigmaStarInvKappaMean, neg_neg, neg_zero] using h
  have hB' : (annealedBlockMatrix μ (cubeSet (originCube d n))).upperLeft =
      shellAnnealedB μ n • (1 : Mat d) := hB
  have hS' : (annealedBlockMatrix μ (cubeSet (originCube d n))).lowerRight =
      shellAnnealedInverseStar μ n • (1 : Mat d) := hS
  have h := (shellSkewCoeffLaw_carrier ν hν hκ).integral_restrictionResponseJObservableCubeSet_eq_quadratic_annealedBlockMatrix
    (originCube d n) p q (integrable_shell_coarseBlocks hP hκ ν hν _)
  change 2 * (∫ a, restrictionResponseJObservableCubeSet (originCube d n) p q a ∂μ) = _
  rw [h, hL, hS', hB', vecDot_matVecMul_smul_one, vecDot_matVecMul_smul_one]
  rw [show matVecMul (0 : Mat d) p = 0 by exact Matrix.zero_mulVec p, vecDot_zero_right]
  ring

theorem shell_expectedResponse_antitone (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (p q : Vec d) :
    let μ := shellSkewCoeffLaw P ν hκ
    Antitone (fun n : ℤ => expectedResponseJCubeSet μ (originCube d n) p q) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  let f (R : TriadicCube d) := restrictionResponseJObservableCubeSet R p q
  have hC := shellSkewCoeffLaw_carrier ν hν hκ
  have hI (R : TriadicCube d) : Integrable (f R) μ :=
    hC.integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube R p q
      (integrable_shell_coarseBlocks hP hκ ν hν R)
  change Antitone (fun n : ℤ => expectedResponseJCubeSet μ (originCube d n) p q)
  intro n m hnm
  let Q := originCube d m
  let j := Int.toNat (m - n)
  have he : n ≤ Q.scale := hnm
  have hj : Int.toNat (Q.scale - n) = j := rfl
  have hA : f Q ≤ᵐ[μ] fun a => descendantsAverage Q j (fun R => f R a) := by
    filter_upwards [hC.ae_locallyUniformlyEllipticField] with a ha
    simpa only [f, hj] using
      restrictionResponseJObservableCubeSet_le_descendantsAverage_cubeSet_of_aelocallyUniformlyEllipticField ha Q he p q
  have hInt : Integrable (fun a => descendantsAverage Q j (fun R => f R a)) μ :=
    integrable_descendantsAverage (fun R _ => hI R)
  calc
    _ ≤ ∫ a, descendantsAverage Q j (fun R => f R a) ∂μ := integral_mono_ae (hI Q) hInt hA
    _ = descendantsAverage Q j (fun R => ∫ a, f R a ∂μ) :=
      integral_descendantsAverage_eq_descendantsAverage_integral (fun R _ => hI R)
    _ = _ := by
      have hR (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
          (∫ a, f R a ∂μ) = expectedResponseJCubeSet μ (originCube d n) p q := by
        have hRm : R ∈ descendantsAtScale Q n := by
          rwa [descendantsAtScale_eq_descendantsAtDepth Q he, hj]
        have hRs := scale_eq_of_mem_descendantsAtScale hRm
        change expectedResponseJCubeSet μ R p q = _
        rw [shell_expectedResponse_cube_eq_origin hP hκ ν hν, hRs]
      calc
        _ = descendantsAverage Q j (fun _ => expectedResponseJCubeSet μ (originCube d n) p q) :=
          by dsimp only [descendantsAverage]; rw [Finset.sum_congr rfl hR]
        _ = _ := descendantsAverage_const _ _ _

end SpontaneousStochasticity.Grad
