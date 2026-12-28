module

public import SpontaneousStochasticity.Deductions.FellerEndpoint.Occupation
import SpontaneousStochasticity.Deductions.Invariance.Limit
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SpontaneousStochasticity.Gauge.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Closed.EventSupport
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Compact-uniform convergence and the full discounted integral -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory MarkovProcess TopologicalSpace Set
open MarkovProcess.Semigroup Energyform
open scoped BoundedContinuousFunction NNReal ENNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L) (j : A)

variable (hlaws : PathResults.viscousLawsStmt)

include hL hlaws in
/-- Compact-uniform convergence preserves weak continuity in the start. -/
theorem limit_continuous : Continuous (L j) := by
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply e.isEmbedding.continuous_iff.mpr
  have hu (B : Set (Vec d)) (hB : IsCompact B) := Deductions.Invariance.limit_uniform hL j B hB
  have hc (n : ℕ) := (hlaws.1 d hd γ hg ⟨j.1, hA j.2⟩).1.comp
    (continuous_const.prodMk (continuous_id : Continuous (id : Vec d → Vec d)) :
      Continuous (fun x : Vec d => (Deductions.Invariance.viscositySequence n, x)))
  exact (tendstoLocallyUniformly_iff_forall_isCompact.mpr hu).continuous
    (Eventually.of_forall fun n => e.continuous.comp (hc n)).frequently

/-- The expected discounted occupation is continuous as a functional of the path law. -/
def discountedPathTest (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    ContinuousPath (Vec d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => ∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * f (w t.toNNReal))
    (by
      apply continuous_of_dominated (bound := fun t => Real.exp (-(lam : ℝ) * t) * ‖f‖)
      · intro w
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          (f.continuous.measurable.comp (w.continuous.measurable.comp measurable_real_toNNReal))).aestronglyMeasurable
      · intro w
        exact Eventually.of_forall fun t => by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le
      · exact (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
      · exact Eventually.of_forall fun t =>
          continuous_const.mul (f.continuous.comp (ContinuousPath.continuous_eval t.toNNReal)))
    (‖f‖ * (lam : ℝ)⁻¹)
    (fun w => by
      rw [← StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero lam.2,
        mul_comm ‖f‖, ← integral_mul_const]
      apply norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 lam.2).mul_const _)
      exact Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le)

include hL in
/-- The compact-uniform path selection passes to the whole-space resolvent at each start. -/
theorem discounted_limit {ν : ℕ → Set.Ioi (0 : ℝ)}
    (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun n => energyform_pathLaplace
      (Viscous.livePathLawFor hd hg ⟨j.1, hA j.2⟩ (ν n)) ⊤ lam f x)
      atTop (𝓝 (energyform_pathLaplace (L j) ⊤ lam f x)) := by
  simp_rw [energyform_pathLaplace_eq_occupation]
  apply ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (discountedPathTest lam f)).tendsto _).comp
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply e.isInducing.tendsto_nhds_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j _ (isCompact_singleton (x := x)) ε hε
  exact (hν.eventually_lt_const hδ).mono fun n hn => hclose (ν n) hn x (mem_singleton x)

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
