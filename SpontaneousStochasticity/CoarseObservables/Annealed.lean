module

public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure.AnnealedLimitPassage
import Homogenization.CoarseGraining.CoarseBounds.AeBridge
import Homogenization.CoarseGraining.OriginCubeOpenBridge

/-! # The annealed limit for the locally defined cutoff -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure
open Homogenization Homogenization.Book Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {gamma cstar : ℝ}

/-- The local coefficient extended by its constant symmetric part outside
the closed window. The coarse matrix uses only its restriction to the window. -/
@[expose] noncomputable def localCutoffCoeff (U : Set (Vec d)) [CompactSpace (closure U)]
    (j : ShellSequence d) (m : ℤ) (nu : ℝ) : CoeffField d := by
  classical
  exact fun x => nu • (1 : Mat d) +
    if hx : x ∈ closure U then localCutoff U m j ⟨x, hx⟩ else 0

/-- On the window, the local coefficient agrees with the global ABK
coefficient for every sample of the ABK convergence carrier. -/
theorem localCutoffCoeff_ae_eq_abk_cutoff {U : Set (Vec d)} [CompactSpace (closure U)]
    (hU : MeasurableSet U) (j : Cutoff.CutoffSample d) (m : ℤ) (nu : ℝ) :
    localCutoffCoeff U j.1 m nu =ᵐ[volumeMeasureOn U] (Cutoff.coefficientCutoff nu m j).toFun := by
  filter_upwards [ae_restrict_mem hU] with x hx
  have hx' : x ∈ closure U := subset_closure hx
  rw [localCutoffCoeff, dite_eq_left hx', localCutoff_eq_abk_cutoff, Cutoff.coefficientCutoff_apply]

theorem cutoff_isCompact_closure_openCubeSet (Q : TriadicCube d) :
    IsCompact (closure (openCubeSet Q)) :=
  (isBoundedDomain_openCubeSet Q).isBounded.isCompact_closure

/-- The expected local coarse matrix converges to the doubled matrix
with scalar blocks given by the canonical effective diffusivity. -/
theorem annealed_localCutoff_tendsto
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) :
    let M := cutoffABKModel P hP nu
    let s := (effectiveDiffusivity P hP m nu : ℝ)
    Tendsto (fun n : ℕ =>
      let U := openCubeSet (originCube d (n : ℤ))
      letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet _)
      fun α β : BlockCoord d =>
        ∫ j : Cutoff.CutoffSample d,
          toFullBlockMat (coarseBlockMatrix U (localCutoffCoeff U j.1 m nu.1)) α β
            ∂(Cutoff.cutoffSampleLaw M).toMeasure)
      atTop (𝓝 (toFullBlockMat (Ch02.blockDiag (s • (1 : Mat d)) (s⁻¹ • (1 : Mat d))))) := by
  let M := cutoffABKModel P hP nu
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have he (n : ℕ) :
      let U := openCubeSet (originCube d (n : ℤ))
      letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet _)
      (fun α β : BlockCoord d =>
        ∫ j : Cutoff.CutoffSample d,
          toFullBlockMat (coarseBlockMatrix U (localCutoffCoeff U j.1 m nu.1)) α β
            ∂(Cutoff.cutoffSampleLaw M).toMeasure) =
        toFullBlockMat (Ch04.annealedBlockMatrixAtScale (Cutoff.coefficientCutoffLaw M m) (n : ℤ)) := by
    intro U
    ext α β
    change _ = blockMatEntry
      (Ch04.annealedBlockMatrixAtScale (Cutoff.coefficientCutoffLaw M m) (n : ℤ)) α β
    rw [← blockBasis_pairing, blockVecDot_annealedBlockMatrixAtScale_eq_integral_cutoffSampleLaw]
    apply integral_congr_ae
    filter_upwards with j
    rw [blockBasis_pairing, coarseBlockMatrix_cubeSet_originCube_eq_openCubeSet]
    let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
      (cutoff_isCompact_closure_openCubeSet (originCube d (n : ℤ)))
    have h := localCutoffCoeff_ae_eq_abk_cutoff (U := U)
      (isOpen_openCubeSet (originCube d (n : ℤ))).measurableSet j m nu.1
    rw [coarseBlockMatrix_congr_of_ae_eq h]
    rfl
  have hseq := funext he
  dsimp only at hseq ⊢
  rw [hseq]
  exact (effectiveDiffusivity_characterization P hP m nu).2.1

/-- The annealed limit integrated directly against the original shell law. -/
theorem annealed_localCutoff_tendsto_shellLaw
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : {v : ℝ // 0 < v}) :
    let s := (effectiveDiffusivity P hP m nu : ℝ)
    Tendsto (fun n : ℕ =>
      let U := openCubeSet (originCube d (n : ℤ))
      letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet _)
      fun α β : BlockCoord d =>
        ∫ j : ShellSequence d,
          toFullBlockMat (coarseBlockMatrix U (localCutoffCoeff U j m nu.1)) α β ∂P.toMeasure)
      atTop (𝓝 (toFullBlockMat (Ch02.blockDiag (s • (1 : Mat d)) (s⁻¹ • (1 : Mat d))))) := by
  let M := cutoffABKModel P hP nu
  have he := MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hm : Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d)
      (Cutoff.cutoffSampleLaw M).toMeasure = P.toMeasure := Cutoff.map_cutoffSampleLaw_val M
  have hi (g : ShellSequence d → ℝ) :
      (∫ j : Cutoff.CutoffSample d, g j.1 ∂(Cutoff.cutoffSampleLaw M).toMeasure) =
        ∫ j, g j ∂P.toMeasure := by
    rw [← hm]
    exact (he.integral_map g).symm
  have h := annealed_localCutoff_tendsto P hP m nu
  dsimp only at h ⊢
  convert h using 1
  funext n α β
  exact (hi _).symm

end SpontaneousStochasticity.CoarseObservables
