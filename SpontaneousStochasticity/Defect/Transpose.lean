module

public import SpontaneousStochasticity.Defect.Class
public import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledAdjointEllipticity
import SpontaneousStochasticity.Tiling.MatchedResponse
import Homogenization.Book.Ch02.Theorems.HomogenizationError.AEEq
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # Transposition preserves the fixed-cutoff observables -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube scalarMatrix)
open Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.CoarseEllipticity
open CoarseObservables (relativeCoarseEllipticity)
open Grad MeasureTheory

private theorem finiteCutoff_blockDefect_adjoint {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {v : ℝ // 0 < v}) :
    normalizedBlockResponseMax Q (adjointFamily F) (scalarMatrix s₀) =
      normalizedBlockResponseMax Q F (scalarMatrix s₀) := by
  rw [Tiling.tiling_cubeDefect_eq_scalar_sup, Tiling.tiling_cubeDefect_eq_scalar_sup]
  apply congrArg sSup
  ext x
  simp only [Set.mem_ofPred_eq, adjointFamily_coeffOn]
  simp only [responseJ_eq_ofAEEq (F.coeffOn Q).transpose_transpose_aeeq, or_comm]

/-- At fixed reference the ellipticity and order-two defect are unchanged
by transposition, on each realization and cube. -/
theorem finiteCutoff_gauges_adjoint {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s : ℝ) (s₀ : {v : ℝ // 0 < v}) :
    relativeCoarseEllipticity Q (adjointFamily F) s s₀ = relativeCoarseEllipticity Q F s s₀ ∧
      HomogenizationErrorOnCube Q s .infinity (.finite 2) (adjointFamily F) (scalarMatrix s₀) =
        HomogenizationErrorOnCube Q s .infinity (.finite 2) F (scalarMatrix s₀) := by
  constructor
  · simp only [relativeCoarseEllipticity, LambdaSq_adjointFamily, lambdaSq_adjointFamily]
  · unfold HomogenizationErrorOnCube HomogenizationError HomogenizationErrorFinite
    simp only [scaleResponseAtScale, maxDescendantNormalizedBlockResponseAtScale, finiteCutoff_blockDefect_adjoint]

/-- Transposing the positive-viscosity sample agrees with changing the
sign of its skew field, hence gives the same two gauges pointwise. -/
theorem finiteCutoff_sample_gauges_neg {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (s : ℝ) (s₀ : {v : ℝ // 0 < v}) (ω : ShellSequence d) :
    let F := finiteRangeCoeffFamily hκ ν ω
    let G := finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν ω
    relativeCoarseEllipticity Q G s s₀ = relativeCoarseEllipticity Q F s s₀ ∧
      HomogenizationErrorOnCube Q s .infinity (.finite 2) G (scalarMatrix s₀) =
        HomogenizationErrorOnCube Q s .infinity (.finite 2) F (scalarMatrix s₀) := by
  intro F G
  have he : TriadicCoeffFamily.AEEq G (adjointFamily F) := by
    intro R
    apply Filter.Eventually.of_forall
    intro x
    change ν.1 • (1 : Mat d) + -κ ω x = (ν.1 • (1 : Mat d) + κ ω x).transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  obtain ⟨hZ, hη⟩ := finiteCutoff_gauges_adjoint Q F s s₀
  refine ⟨?_, (HomogenizationErrorOnCube_eq_ofAEEq he Q s .infinity (.finite 2) _).trans hη⟩
  unfold relativeCoarseEllipticity at *
  rw [LambdaSq_eq_ofAEEq he, lambdaSq_eq_ofAEEq he]
  exact hZ

end SpontaneousStochasticity.Defect
