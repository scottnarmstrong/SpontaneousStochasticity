module

public import SpontaneousStochasticity.Deductions.Invariance.Measure
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Invariance.Viscous
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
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
import SpontaneousStochasticity.Markov.TestError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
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
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Compact pairings on an arbitrary locus of inviscid convergence -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory PathResults Resolvent Set Viscous
open Interfaces.Event Interfaces.Invariance
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- A positive sequence of viscosities tending to zero. -/
@[expose] def viscositySequence (n : ℕ) : Ioi (0 : ℝ) :=
  ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩

theorem viscositySequence_tendsto : Tendsto (fun n => (viscositySequence n).1) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The locally uniform convergence in the limiting-law hypothesis, written
in the metric space of probability measures. -/
theorem limit_uniform {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    {V : OmegaReg d γ → Ioi (0 : ℝ) → Family d}
    (hL : IsInviscidLimitFamily P V A hreg L) (j : A) (B : Set (Vec d)) (hB : IsCompact B) :
    letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
    TendstoUniformlyOn (fun n => e ∘ V ⟨j.1, hreg j.2⟩ (viscositySequence n))
      (e ∘ L j) atTop B := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  dsimp only
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j B hB ε hε
  filter_upwards [viscositySequence_tendsto.eventually_lt_const hδ] with n hn x hx
  rw [dist_comm]
  exact hclose (viscositySequence n) hn x hx

theorem limit_weak {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    {V : OmegaReg d γ → Ioi (0 : ℝ) → Family d}
    (hL : IsInviscidLimitFamily P V A hreg L) (j : A) (x : Vec d) :
    Tendsto (fun n => V ⟨j.1, hreg j.2⟩ (viscositySequence n) x) atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply e.isInducing.tendsto_nhds_iff.mpr
  exact (limit_uniform hL j {x} isCompact_singleton).tendsto_at (mem_singleton x)

/-- A locally uniform limit of continuous viscous families is continuous
in the starting point. -/
theorem limit_continuous (hV : viscousLawsStmt) (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    Continuous (L j) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply e.isEmbedding.continuous_iff.mpr
  have hu (B : Set (Vec d)) (hB : IsCompact B) :
      TendstoUniformlyOn
        (fun n => e ∘ livePathLawFor hd hg ⟨j.1, hreg j.2⟩ (viscositySequence n))
        (e ∘ L j) atTop B := limit_uniform hL j B hB
  have hc (n : ℕ) :
      Continuous (livePathLawFor hd hg ⟨j.1, hreg j.2⟩ (viscositySequence n)) :=
    (hV.1 d hd γ hg ⟨j.1, hreg j.2⟩).1.comp (continuous_const.prodMk continuous_id)
  exact (tendstoLocallyUniformly_iff_forall_isCompact.mpr hu).continuous
    (Eventually.of_forall fun n => e.continuous.comp (hc n)).frequently

private theorem pairing_tendsto {V : ℕ → Family d} {L : Family d}
    (hV : ∀ n, Measurable (V n))
    (hL : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, g x * observe (V n) t f x)
      atTop (𝓝 (∫ x, g x * observe L t f x)) := by
  let F := f.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖f‖)
  · exact fun n => (g.continuous.measurable.mul
      (measurable_observe (hV n) t f)).aestronglyMeasurable
  · exact (g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (observe_norm_le (V n) t f x) (norm_nonneg _)
  · exact ae_of_all _ fun x => tendsto_const_nhds.mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).tendsto (L x)
        |>.comp (hL x))

/-- The two compactly supported viscous pairings converge
on the fixed supports of their spatial factors. -/
theorem limit_compact_adjoint (hV : viscousLawsStmt) (hD : dualityStmt)
    (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    let j' : A := ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩
    ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * observe (L j) t f x) = ∫ x, f x * observe (L j') t g x := by
  dsimp only
  intro t f g hf hg'
  let j' : A := ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩
  let k : OmegaReg d γ := ⟨j.1, hreg j.2⟩
  let k' := killedNegateSample k
  let V := livePathLawFor hd hg
  have hm (sample : OmegaReg d γ) (n : ℕ) : Measurable (V sample (viscositySequence n)) := by
    obtain ⟨K, hK⟩ := ((hV.2 d hd γ hg (viscositySequence n)).2 sample).1.1
    exact hK.1
  have he : (⟨j'.1, hreg j'.2⟩ : OmegaReg d γ) = k' := by
    apply Subtype.ext
    simp only [k', killedNegateSample, k, j']
  have hweak (x : Vec d) :
      Tendsto (fun n => V k' (viscositySequence n) x) atTop (𝓝 (L j' x)) := by
    rw [← he]
    exact limit_weak hL j' x
  have hleft := pairing_tendsto (hm k) (limit_weak hL j) t f g hg'
  have hright := pairing_tendsto (hm k') hweak t g f hf
  refine tendsto_nhds_unique hleft (hright.congr fun n => ?_)
  exact ((viscous_compact_duality hV hD hd hg k (viscositySequence n) t f g hf hg').2.2.1).symm

/-- Lemma 8.4(i) for every regular stream and every supplied inviscid locus. -/
theorem dissInvariance (hV : viscousLawsStmt) (hD : dualityStmt)
    (_hSelection : selectionPropStmt) : dissInvarianceStmt := by
  intro d hd γ hg V
  have hm (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) : Measurable (V j ν) := by
    obtain ⟨K, hK⟩ := ((hV.2 d hd γ hg ν).2 j).1.1
    exact hK.1
  refine ⟨fun j ν => ?_, fun P A hreg L hL j => ?_⟩
  · apply invariance_of_selected_duality (R := V (killedNegateSample j) ν) (hm j ν)
    intro t f g hf hg'
    obtain ⟨hi, _, hp, hv⟩ := viscous_compact_duality hV hD hd hg j ν t f g hf hg'
    exact ⟨hi, hp, hv⟩
  · let j' : A := ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩
    have hc (z : A) : Measurable (L z) := Markov.measurable_selected_of_continuous (limit_continuous hV hd hg hL z)
    exact invariance_of_compact_lintegral (hc j)
      (compact_lintegral_of_duality (hc j) (hc j') (limit_compact_adjoint hV hD hd hg hL j))

end

end SpontaneousStochasticity.Deductions.Invariance
