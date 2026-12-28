module

public import SpontaneousStochasticity.Statements.Defs.PathTransition
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Resolvent.Killed.Representative
public import MarkovProcess.Semigroup.PositiveShift
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Viscous.Tests.Basic
import SpontaneousStochasticity.Viscous.Tests.Gaps
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The time Laplace representation of the viscous killed resolvent -/

public section

namespace SpontaneousStochasticity.Invariance

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Resolvent Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d : ℕ}

/-- Bounded observations are integrable for the law restricted to surviving paths. -/
theorem integrable_dissipation_path_transition (L : Vec d → PathLaw d)
    (G : TopologicalSpace.Opens (Vec d)) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Integrable (fun w : ContinuousPath (Vec d) => f (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime G w}) :=
  (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp (ContinuousPath.continuous_eval t).measurable
      ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => f.norm_coe_le_norm (w t))

/-- The Dirichlet representative on a cube is the Laplace transform of path
transitions restricted to strict survival. The sample may have either sign. -/
theorem diss_killed_laplace [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Set.Ioi (0 : ℝ)) {L : Vec d → PathLaw d} (hL : IsViscousPathFamily hg j nu L)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : PositiveShift)
    (f : Vec d →ᵇ ℝ) (load : ScalarL2 (openCube z r))
    (hbounded : MemLp load ∞ (volume.restrict (openCube z r)))
    (hload : load =ᵐ[volume.restrict (openCube z r)] (f : Vec d → ℝ))
    {x : Vec d} (hx : x ∈ openCube z r) :
    let G : TopologicalSpace.Opens (Vec d) :=
      ⟨openCube z r, (killed_openCube_domain z r).isOpen⟩
    killedResolventRep hd hg j z hr nu.property lam.property.le load hbounded
      ⟨x, subset_closure hx⟩ =
      ∫ t in Ici (0 : ℝ), Real.exp (-(lam : ℝ) * t) *
        pathTransition L G t.toNNReal f x
          (integrable_dissipation_path_transition L G t.toNNReal f x) := by
  classical
  dsimp only
  let Q := openCube z r
  let g := restrictBCF Q f
  have hQ : IsOpen Q := (killed_openCube_domain z r).isOpen
  have hdata : load =ᵐ[volume.restrict Q] extendCubeDatum Q g := by
    filter_upwards [hload, ae_restrict_mem (μ := volume) hQ.measurableSet] with y hy hyQ
    rw [hy, extendCubeDatum_apply, dite_eq_left hyQ]
    rfl
  obtain ⟨u, v, hv, hu, hw, hocc⟩ := (hL.2 z r hr).2 lam lam.property.le g
  have hc := killedResolvent_eq_of_weak_lift hg j z r nu.property lam.property.le load u
    (IsScalarForcedWeakSolution.congr_datum
      (by simpa only [extendCubeDatum_apply] using hw)
      (hdata.mono fun _ hy => congrArg (fun a : ℝ => a - _) hy))
  have he := (killedResolventRep_spec hd hg j z hr nu.property lam.property.le load hbounded v).1
    ⟨hv, by
      rw [← hc, ZeroTraceSobolev.toL2_ofH10Function]
      filter_upwards [hu, u.toH1Function.coeFn_toScalarL2] with y hy hy' hyQ
      exact hy'.trans (hy hyQ)⟩
  rw [← he, hocc x hx]
  simp only [← extendCubeDatum_apply]
  change (∫ w, cubeOccupation Q lam g w ∂(L x).toMeasure) = _
  rw [integral_viscous_cubeOccupation_swap z r hQ lam g (L x)]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  let S := {w : ContinuousPath (Vec d) |
    (t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  have hS : MeasurableSet S := ContinuousPath.measurableSet_lt_exitTime Q hQ t.toNNReal
  change _ = Real.exp (-(lam : ℝ) * t) * ∫ w in S, f (w t.toNNReal) ∂(L x).toMeasure
  rw [← integral_const_mul, ← integral_indicator hS]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  have ht : ENNReal.ofReal t = (t.toNNReal : ℝ≥0∞) := rfl
  rw [ht]
  change (if w ∈ S then _ else _) = _
  by_cases hw : w ∈ S
  · rw [ite_eq_left hw, indicator_of_mem hw, extendCubeDatum_apply,
      dite_eq_left (ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal hw)]
    rfl
  · rw [ite_eq_right hw, indicator_of_notMem hw]

end SpontaneousStochasticity.Invariance
