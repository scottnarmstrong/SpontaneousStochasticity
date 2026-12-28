module

public import SpontaneousStochasticity.Defect.Class
public import Homogenization.Book.Ch04.Theorems.Expectations
import SpontaneousStochasticity.Defect.FineDefect
import SpontaneousStochasticity.Grad.AnnealedIntegrability
import SpontaneousStochasticity.Tiling.MatchedResponse
import Homogenization.Book.Ch05.Theorems.Section53.WeakNormsMaximizer.EnergyDefect

/-! # The matched-load response on shell samples -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad

/-- The expected response, pulled back to the original shell measure
at an arbitrary tile, is the directional mean defect for matched loads. -/
theorem finiteCutoff_integral_sample_response {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) (e : Vec d) (he : vecNormSq e = 1) :
    let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
    let μ := shellSkewCoeffLaw P ν hκ
    let s := Real.sqrt (shellEffectiveConductivity μ)
    let J := fun ω => Ch04.restrictionResponseJObservableCubeSet Q (s⁻¹ • e) (s • e) (a ω)
    Integrable J P.toMeasure ∧ (∫ ω, J ω ∂P.toMeasure) = shellMeanDefect μ Q.scale := by
  intro a μ s J
  let f := Ch04.restrictionResponseJObservableCubeSet Q (s⁻¹ • e) (s • e)
  have ha : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have hf : Integrable f μ :=
    (shellSkewCoeffLaw_carrier ν.1 ν.2 hκ).integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
      Q _ _ (integrable_shell_coarseBlocks hP hκ ν.1 ν.2 Q)
  refine ⟨hf.comp_measurable ha, ?_⟩
  change (∫ ω, f (a ω) ∂P.toMeasure) = _
  rw [← integral_map ha.aemeasurable hf.aestronglyMeasurable]
  change Ch04.expectedResponseJCubeSet μ Q _ _ = _
  rw [shell_expectedResponse_cube_eq_origin hP hκ ν.1 ν.2]
  exact (shell_meanDefect_eq_expectedResponse hP hκ ν.1 ν.2 Q.scale e he).symm

/-- A matched scalar response is nonnegative and is bounded above by
the one-cube relative ellipticity. -/
theorem finiteCutoff_sample_response_le_ellipticity {d : ℕ} [NeZero d]
    (a : RegCoeffField d) (ha : Ch04.AELocallyUniformlyEllipticField a)
    (Q : TriadicCube d) (s₀ : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1) :
    let F := Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha
    let s := Real.sqrt (s₀ : ℝ)
    let J := Ch04.restrictionResponseJObservableCubeSet Q (s⁻¹ • e) (s • e) a
    0 ≤ J ∧ J ≤ CoarseObservables.relativeCoarseEllipticity Q F (1 / 48) s₀ := by
  intro F s J
  have hJ : J = Ch02.responseJ (Ch02.cubeDomain Q) (F.coeffOn Q) (s⁻¹ • e) (s • e) := by
    exact (Ch05.Section53.JUpperBoundWeakNorms.responseJOnDependentFamily_eq_restrictionResponseJObservableCubeSet
      a ha Q _ _).symm
  have hD := finiteCutoff_depth_defect_le_ellipticity Q F s₀ 0
  have hself : Ch02.maxDescendantNormalizedBlockResponseAtScale Q Q.scale F (scalarMatrix s₀) =
      Ch02.normalizedBlockResponseMax Q F (scalarMatrix s₀) := by
    simp [Ch02.maxDescendantNormalizedBlockResponseAtScale, Ch02.finsetSupReal]
  norm_num only [Int.ofNat_eq_natCast, Nat.cast_zero, sub_zero, zero_div, Real.rpow_zero, one_mul] at hD
  rw [hself] at hD
  exact ⟨Ch04.restrictionResponseJObservableCubeSet_nonneg Q _ _ a,
    (hJ.trans_le (Tiling.tiling_matched_response_le_cubeDefect Q F s₀ e he)).trans hD⟩

end SpontaneousStochasticity.Defect
