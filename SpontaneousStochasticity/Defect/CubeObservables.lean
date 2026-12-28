module

public import SpontaneousStochasticity.Defect.Class
public import SpontaneousStochasticity.Defect.Locality
import Homogenization.Book.Ch04.Theorems.BlockResponseConcentration
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl

/-! # Local representatives of the cube observables -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The full coarse matrix, viewed on shell samples, has a representative in
the restriction evaluation σ-algebra of the tile. -/
theorem finiteCutoff_exists_local_block (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) :
    ∃ B : ShellSequence d → FullBlockMat d,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet Q)) _ B ∧
        (fun ω => toFullBlockMat (Ch02.coarseBlockMatrix (Ch02.cubeDomain Q)
          ((finiteRangeCoeffFamily hκ ν ω).coeffOn Q))) =ᵐ[P.toMeasure] B := by
  let a (ω : ShellSequence d) := Grad.skewRegCoeff ν (Grad.shellSkewContinuous hκ.2.1 ω)
  have ha : Measurable a := (Grad.measurable_skewRegCoeff ν).comp (Grad.measurable_shellSkewContinuous hκ)
  obtain ⟨B, hB, he⟩ :=
    Ch04.exists_isRestrictionLocalRandomVariable_ae_eq_coarseFullBlockMatrix_cubeSet
      (Grad.shellSkewCoeffLaw_carrier ν.1 ν.2 hκ) Q
  refine ⟨B ∘ a, finiteCutoff_measurable_localObservable hκ ν _ hB, ?_⟩
  have h := ae_of_ae_map (μ := P.toMeasure) (f := a) ha.aemeasurable he
  filter_upwards [h] with ω hω
  change _ = B (a ω)
  rw [← hω]
  exact congrArg toFullBlockMat
    (Ch04.RestrictionLawCarrier.coarseBlockMatrix_cubeSet_eq_ch02_coarseBlockMatrix_of_aelocallyUniformlyEllipticField
      (Grad.skewRegCoeff_locallyUniformlyElliptic ν ν.2
        (Grad.shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)) Q).symm

omit [NeZero d] in
private theorem finiteCutoff_continuous_norm {X : Type*} [TopologicalSpace X]
    (M : X → Mat d) (hM : Continuous M) :
    Continuous (fun x => Ch02.matrixNorm (M x)) := by
  let T : Mat d →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  exact (T.continuous_of_finiteDimensional.comp hM).norm

/-- Both operator-norm blocks have local representatives on the tile, for
the concentration of the coarse ellipticity. -/
theorem finiteCutoff_exists_local_coarse_blocks (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) :
    ∃ B S : ShellSequence d → ℝ,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet Q)) _ B ∧
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet Q)) _ S ∧
      (fun ω => Ch02.coarseBMatrixNorm Q (finiteRangeCoeffFamily hκ ν ω)) =ᵐ[P.toMeasure] B ∧
      (fun ω => Ch02.coarseSigmaStarInvMatrixNorm Q (finiteRangeCoeffFamily hκ ν ω)) =ᵐ[P.toMeasure] S := by
  obtain ⟨A, hA, he⟩ := finiteCutoff_exists_local_block hκ ν Q
  let B (A : FullBlockMat d) : Mat d := fun i j => A (.inl i) (.inl j)
  let S (A : FullBlockMat d) : Mat d := fun i j => A (.inr i) (.inr j)
  have hcB : Continuous B := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply (Sum.inl j : BlockCoord d)).comp (continuous_apply (Sum.inl i : BlockCoord d))
  have hcS : Continuous S := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply (Sum.inr j : BlockCoord d)).comp (continuous_apply (Sum.inr i : BlockCoord d))
  refine ⟨fun ω => Ch02.matrixNorm (B (A ω)), fun ω => Ch02.matrixNorm (S (A ω)),
    (finiteCutoff_continuous_norm B hcB).measurable.comp hA,
    (finiteCutoff_continuous_norm S hcS).measurable.comp hA, ?_, ?_⟩
  · filter_upwards [he] with ω hω
    rw [← hω]
    exact congrArg Ch02.matrixNorm (Ch02.coarseBlockMatrix_upperLeft _ _).symm
  · filter_upwards [he] with ω hω
    rw [← hω]
    exact congrArg Ch02.matrixNorm (Ch02.coarseBlockMatrix_lowerRight _ _).symm

end SpontaneousStochasticity.Defect
