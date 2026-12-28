module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Viscous.Tests.Cube

/-! # Applying the supplied viscous uniqueness to arbitrary families -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization MarkovProcess MeasureTheory Set PathResults Viscous
open scoped Distributions BoundedContinuousFunction ENNReal

noncomputable section

variable {d : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))

/-- The conservative strong Markov property gives deterministic restart. -/
theorem markov_of_viscous {L : Family d} (hL : IsViscousPathFamily hg j ν L) :
    markovFamily L := by
  obtain ⟨K, hM⟩ := hL.1
  exact ⟨hM.1, hM.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hM⟩

/-- The smooth centered-cube tests suffice to identify a competing family
with the canonical family, by the supplied Proposition 7.8. -/
theorem identify (hv : viscousLawsStmt) {L : Family d}
    (hL : IsViscousPathFamily hg j ν L) : L = livePathLawFor hd hg j ν := by
  let : NeZero d := ⟨by omega⟩
  apply (hv.1 d hd γ hg j).2 ν L (markov_of_viscous hg j ν hL)
  intro M a ha f
  let r := (3 : ℝ)^M.val
  have hr : 0 < r := by dsimp [r]; positivity
  let F : openCube (0 : Vec d) r →ᵇ ℝ := restrictCubeContinuous 0 r ⟨⇑f, f.continuous⟩
  have he : extendCubeDatum (openCube 0 r) F = ⇑f := by
    classical
    funext x
    rw [extendCubeDatum_apply]
    by_cases hx : x ∈ openCube (0 : Vec d) r
    · rw [dite_eq_left hx]
      rfl
    · rw [dite_eq_right hx]
      symm
      exact image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)
  let v := viscousCubeRep hg j ν hd 0 hr a ha.le _
    (measurable_extendCubeDatum 0 r F) (abs_extendCubeDatum_le_norm 0 r F)
  obtain ⟨hz, u, hu, hw⟩ := viscousCubeRep_spec hg j ν hd 0 hr a ha.le _
    (measurable_extendCubeDatum 0 r F) (abs_extendCubeDatum_le_norm 0 r F)
  refine ⟨⇑v, ⟨v.continuous, hz, u, hu, ?_⟩, ?_⟩
  · rw [he, funext (viscousAnalyticData_a hg j ν hd)] at hw
    exact hw
  · intro x hx
    have h := viscousCubeRep_eq_competitor_occupation hd hL 0 hr a ha.le F hx
    change v x = ∫ w, occupationIntegral (openCube 0 r) a (extendCubeDatum (openCube 0 r) F) w ∂(L x).toMeasure at h
    rw [he] at h
    exact h

end
end SpontaneousStochasticity.Deductions.Chain
