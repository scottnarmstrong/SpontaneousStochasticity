module

public import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.PathModulus.CompactPathLimit
import SpontaneousStochasticity.PathModulus.ViscousContinuity
import SpontaneousStochasticity.PathModulus.TransitionLimit
import SpontaneousStochasticity.Markov.TestError
import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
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
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The whole future law for any supplied compact-uniform inviscid limit -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Event Interfaces.Markov Interfaces.Pathmod
open scoped BoundedContinuousFunction NNReal Topology

private noncomputable def pathModulus_expectation {d : ℕ} (F : ContinuousPath (Vec d) →ᵇ ℝ)
    (V : Vec d → PathLaw d) (hV : Continuous V) : Vec d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ w, F w ∂(V x).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hV)
    ‖F‖ (fun x => Markov.norm_pathLaw_integral_le (V x) F)

private theorem pathModulus_test_at_coordinate {d : ℕ}
    (P : ℕ → Vec d →ᵇ ℝ) (Q : Vec d →ᵇ ℝ)
    (hU : ∀ K : Set (Vec d), IsCompact K →
      TendstoUniformlyOn (fun n y => P n y) (fun y => Q y) atTop K)
    (G : ContinuousPath (Vec d) →ᵇ ℝ) (t : ℝ≥0) (K : Set (ContinuousPath (Vec d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n w => G w * P n (w t)) (fun w => G w * Q (w t)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (‖G‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he := Metric.tendstoUniformlyOn_iff.mp
    (hU (ContinuousPath.eval t '' K) (hK.image (ContinuousPath.continuous_eval t))) δ hδ
  filter_upwards [he] with n hn
  intro w hw
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hdist : ‖Q (w t) - P n (w t)‖ < δ := by
    rw [← dist_eq_norm]
    exact hn (w t) ⟨w, hw, rfl⟩
  have hG := G.norm_coe_le_norm w
  refine (mul_le_mul hG hdist.le (norm_nonneg _) (norm_nonneg _)).trans_lt ?_
  dsimp [δ]
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  have heq : ε * (‖G‖ + 1) = ‖G‖ * ε + ε := by ring
  rw [heq]
  linarith only [hε]

private theorem pathModulus_limit_stopped_tests {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hL : selectedCompactUniform hd hg j L)
    (x : Vec d) (t : ℝ≥0) (G F : ContinuousPath (Vec d) →ᵇ ℝ) :
    (∫ w, G (ContinuousPath.stoppedPath t w) * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, G (ContinuousPath.stoppedPath t w) * (∫ v, F v ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let V (n : ℕ) := Viscous.livePathLawFor hd hg j (Cellprob.cellDyadicViscosity n)
  obtain ⟨hC, hU⟩ := pathModulus_continuous_and_compact_test_limit hd hg j L hL
  have hWeak : Tendsto (fun n => V n x) atTop (𝓝 (L x)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro W
    exact (hU W {x} isCompact_singleton).tendsto_at (mem_singleton x)
  let A := G.compContinuous ⟨ContinuousPath.stoppedPath t, ContinuousPath.continuous_stoppedPath_operator t⟩
  let S := F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let eT : C(ContinuousPath (Vec d), Vec d) := ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  let U := pathModulus_expectation F L hC
  let W (n : ℕ) := pathModulus_expectation F (V n) (viscousPathLawFor_continuous hd hg j _)
  let test (n : ℕ) := A * (W n).compContinuous eT
  let limitTest := A * U.compContinuous eT
  have htest (K : Set (ContinuousPath (Vec d))) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n w => test n w) (fun w => limitTest w) atTop K :=
    pathModulus_test_at_coordinate W U (hU F) A t K hK
  have hBound (n : ℕ) (w : ContinuousPath (Vec d)) :
      ‖test n w - limitTest w‖ ≤ ‖A‖ * (2 * ‖F‖) := by
    change ‖A w * W n (w t) - A w * U (w t)‖ ≤ _
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (A.norm_coe_le_norm w) ((norm_sub_le _ _).trans ?_)
      (norm_nonneg _) (norm_nonneg _)
    rw [two_mul]
    exact add_le_add (Markov.norm_pathLaw_integral_le (V n (w t)) F)
      (Markov.norm_pathLaw_integral_le (L (w t)) F)
  have hRight := pathModulus_tendsto_integral_compact_uniform (fun n => V n x) (L x)
    hWeak test limitTest htest _ (by positivity) hBound
  have hLeft := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (A * S)).continuousAt.tendsto.comp
    hWeak
  refine tendsto_nhds_unique hLeft (hRight.congr fun n => ?_)
  obtain ⟨_, hM, _⟩ := Viscous.livePathLawFor_exists_feller hd hg j (Cellprob.cellDyadicViscosity n)
  have hXi : Measurable[ContinuousPath.canonicalFiltration t] A :=
    G.continuous.measurable.comp (Measurable.of_comap_le (Markov.markov_stoppedPath_comap t).le)
  exact (Markov.integral_mul_of_deterministic_restart (Markov.selectedPathKernel (V n) hM.1) x t
    (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t) A F hXi A.isBounded_range
    F.continuous.measurable F.isBounded_range).symm

/-- At each sample with a compact-uniform inviscid limit, joint past and future
tests give deterministic restart for the limit path law. -/
theorem pathModulus_restart_of_compact_uniform {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hUniform : selectedCompactUniform hd hg j L)
    (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) :
    let past := (L x).toMeasure.restrict B
    past.map (ContinuousPath.shift t) = past.bind (fun w => (L (w t)).toMeasure) := by
  have hC := (pathModulus_continuous_and_compact_test_limit hd hg j L hUniform).1
  let Q := Markov.selectedPathKernel L (Markov.measurable_selected_of_continuous hC)
  exact Markov.restart_of_stoppedPath_tests Q x t
    (pathModulus_limit_stopped_tests hd hg j L hUniform x t) B hB

/-- The selected future-law interface, also for supplied loci with only the
compact-uniform convergence assumption. The proof passes joint past and future
tests through the viscous limit. It needs no conditional graph hypotheses. -/
theorem limitMarkovFutureLawStmt_cond : limitMarkovFutureLawStmt := by
  intro d hd gamma hg Asel hA L _ hUniform j x t B hB
  exact pathModulus_restart_of_compact_uniform hd hg ⟨j.1, hA j.2⟩ (L j) (hUniform j) x t B hB

end SpontaneousStochasticity.PathModulus
