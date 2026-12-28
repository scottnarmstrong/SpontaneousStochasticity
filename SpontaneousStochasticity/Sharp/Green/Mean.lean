module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary

/-! Uniform control of the mean lifetime inside a cube. -/

open DivergenceFormProcess.Form DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set

namespace SpontaneousStochasticity.Sharp.Green

open Viscous

/-- The expected lifetime agrees inside the cube with a continuous function
vanishing on the complement, hence is bounded there. -/
public theorem mean_control {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32}
    {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {L : Vec d → PathLaw d}
    (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (z : Vec d) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ openCube z l,
      |∫ w, (ContinuousPath.exitTime (openCube z l) w).toReal ∂(L x).toMeasure| ≤ C := by
  let Q := openCube z l
  let f := BoundedContinuousFunction.const Q (1 : ℝ)
  let v := viscousCubeRep hg j ν hd z hl 0 le_rfl (extendCubeDatum Q f)
    (measurable_extendCubeDatum z l f) (abs_extendCubeDatum_le_norm z l f)
  obtain ⟨R, hRpos, hR⟩ := (viscousCube_domain z l).2.1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    v.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  rw [← viscous_mean_exit_eq_cubeRep hd hL z hl hx, ← Real.norm_eq_abs]
  refine (hC x ?_).trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => hR x hx i

end SpontaneousStochasticity.Sharp.Green
