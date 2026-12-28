module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Deductions.FellerEndpoint.PathLimits
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Invariance.Limit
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
import SpontaneousStochasticity.Markov.FiniteRestart
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Restart of locally uniform limits of viscous path laws -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open SpontaneousStochasticity.Deductions.Invariance
open Filter Homogenization MarkovProcess MeasureTheory PathResults ProbabilityTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem tendsto_restart_error {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L)
    (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    Tendsto (fun n => ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure) atTop (𝓝 0) := by
  have he := ContinuousPath.continuous_eval (alpha := Vec d) t
  let m (n : ℕ) := (V n x).map (ContinuousPath.eval t)
  have hlim : Tendsto m atTop (𝓝 ((L x).map (ContinuousPath.eval t))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hweak x) he
  have htight := isTightMeasureSet_of_isCompact_closure
    (hlim.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε / (2 * (‖Xi‖ + 1))
  let b := a / (2 * ‖F‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb)
  filter_upwards [hlocal K hK a ha] with n hn
  have hm : (V n x).toMeasure {w | w t ∉ K} ≤ ENNReal.ofReal b := by
    have hh := htail _ ⟨m n, mem_range_self n, rfl⟩
    rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hK.measurableSet.compl] at hh
  have htail' : 2 * ‖F‖ * ((V n x).toMeasure {w | w t ∉ K}).toReal ≤ a := by
    calc
      _ ≤ 2 * ‖F‖ * b :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb.le hm) (by positivity)
      _ ≤ (2 * ‖F‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  rw [dist_zero_right]
  have hVb : @Measurable _ _ inferInstance (borel (PathLaw d)) (V n) :=
    (hV n).borel_measurable.mono (le_of_eq BorelSpace.measurable_eq.symm) le_rfl
  refine (Markov.limitMarkov_compactError_bound (V n) L hVb hL
    x t Xi F K hK a ha.le hn).trans_lt ?_
  calc
    _ ≤ ‖Xi‖ * (a + a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htail' a) (norm_nonneg _)
    _ < (‖Xi‖ + 1) * (a + a) :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (add_pos ha ha)
    _ = ε := by dsimp [a]; field_simp; ring

private theorem integral_restart_limit {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L) (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (hMarkov : ∀ n, ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (V n) K)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let X := Xi * F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let U := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ u, F u ∂(L y).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL)
    ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (L y) F)
  let Y := Xi * U.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  have htest (n : ℕ) :
      (∫ w, X w ∂(V n x).toMeasure) - (∫ w, Y w ∂(V n x).toMeasure) =
        ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
          ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure := by
    obtain ⟨_, hM⟩ := hMarkov n
    have h := Markov.integral_mul_of_deterministic_restart (Markov.selectedPathKernel (V n) hM.1) x t
      (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t)
      Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range
    let W := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => ∫ u, F u ∂(V n y).toMeasure)
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (hV n))
      ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (V n y) F)
    let Z := Xi * W.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
    change (∫ w, X w ∂(V n x).toMeasure) = (∫ w, Z w ∂(V n x).toMeasure) at h
    rw [h, ← integral_sub (Z.integrable _) (Y.integrable _)]
    exact integral_congr_ae (ae_of_all _ fun w => (mul_sub (Xi w) _ _).symm)
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hweak x)
  have hzero := (tendsto_restart_error hL hV hweak x t Xi F hlocal).congr
    (fun n => (htest n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hconv X).sub (hconv Y)) hzero)

/-- Deterministic restart passes to the locally uniform limit. -/
theorem limit_restart (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A)
    (hlaws : viscousLawsStmt) :
    ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
      Measurable[ContinuousPath.canonicalFiltration t] Xi →
      (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L j x).toMeasure) =
        ∫ w, Xi w * (∫ u, F u ∂(L j (w t)).toMeasure) ∂(L j x).toMeasure := by
  let s : OmegaReg d γ := ⟨j.1, hreg j.2⟩
  let V (n : ℕ) := livePathLawFor hd hg s (viscositySequence n)
  have hcV (n : ℕ) : Continuous (V n) :=
    (hlaws.1 d hd γ hg s).1.comp (continuous_const.prodMk continuous_id)
  have hc := FellerEndpoint.limit_continuous hd hg hL j hlaws
  refine fun t x Xi F hXi => integral_restart_limit hc hcV (limit_weak hL j)
    (fun n => ((hlaws.2 d hd γ hg (viscositySequence n)).2 s).1.1) x t Xi F hXi ?_
  intro K hK a ha
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let E (p : PathLaw d) := ∫ w, F w ∂p.toMeasure
  let B := E ∘ e.symm
  have hB : Continuous B :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp e.symm.continuous
  have hsK : IsCompact ((e ∘ L j) '' K) := hK.image (e.continuous.comp hc)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp
    (hsK.uniformContinuousAt_of_continuousAt B (fun _ _ => hB.continuousAt)
      (Metric.dist_mem_uniformity ha))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (limit_uniform hL j K hK) δ hδ] with n hn y hy
  have hh := hclose (hn y hy) (mem_image_of_mem (e ∘ L j) hy)
  change dist (B (e (L j y))) (B (e (V n y))) < a at hh
  simpa only [B, Function.comp_apply, Homeomorph.symm_apply_apply, E, dist_comm (E (L j y)),
    dist_eq_norm] using hh.le

end SpontaneousStochasticity.Deductions.FellerEndpoint
