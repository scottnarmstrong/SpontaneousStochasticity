module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.MomentTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Pointwise
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Interfaces.Fixed
import Mathlib.Analysis.Complex.ExponentialBounds
import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.Composite.BlockGauges
import Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional
import Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.UnitCubeTransfer
import SpontaneousStochasticity.Blocks.Fields
import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.ShellScale
import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
import SpontaneousStochasticity.Deductions.Flux.Energy
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Grad.SkewFieldFlux
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import SpontaneousStochasticity.Flux.LocalFields
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Homogenization.Geometry.Translation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Ergodic.Triadic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Homogenization.Geometry.OriginCubeBoundaryPush
import Mathlib.Topology.UniformSpace.HeineCantor
import SpontaneousStochasticity.Flux.Pairing
import Mathlib.Analysis.Normed.Group.Bounded
import Homogenization.Sobolev.L2Ambient
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Cellpair.CubePoincare
import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.WindowIndependence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import SpontaneousStochasticity.Grad.GlobalPotential
import Mathlib.Analysis.Calculus.BumpFunction.Normed

import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Blocksetup.HolderMomentBounds

import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Pairing.Basic
import Homogenization.Sobolev.Foundations.H1Graph.Graph
import Algsuperdiff.Section4.Support.NormalizedL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Prod
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability

import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional.CubeScaling

/-! # The order-24 local Hölder norm of a block potential -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Support Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces Interfaces.Blocksetup Interfaces.Perturb
open scoped ENNReal Matrix.Norms.Elementwise

private theorem blocksetup_orient_stationary {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {m h h₀ : ℤ} (ha : 0 ≤ h₀) (hb : h₀ ≤ h) {κ : ShellSequence d → Vec d → Mat d}
    (hκ : κ ∈ Energy.blockSkewChoices d m h h₀) (adjoint : Bool) :
    Blocks.IsStationarySkewField P (fun ω x => if adjoint then -κ ω x else κ ω x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
  have H : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
    · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) true
  cases adjoint
  · exact H
  · exact Grad.stationarySkewField_neg H

private theorem blocksetup_orient_inverse {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v})
    (s : ℝ) (z : Vec d) (j : ℤ) (k k' : C(Vec d, Mat d))
    (hk : ∀ x, (k x).transpose = -k x) (hk' : ∀ x, (k' x).transpose = -k' x)
    (adjoint : Bool) (he : ∀ x, k' x = if adjoint then -k x else k x) :
    blockInverseEllipticity j s (blockCenteredCoeffFamily ν z k' hk' false) =
    blockInverseEllipticity j s (blockCenteredCoeffFamily ν z k hk adjoint) := by
  apply congrArg (fun x : ℝ => s * x⁻¹)
  apply lambdaSq_eq_ofAEEq
  intro Q
  apply Filter.Eventually.of_forall
  intro x
  rw [block_centeredCoeff_apply, he]
  cases adjoint
  · rw [block_centeredCoeff_apply]
    rfl
  · change ν.1 • (1 : Mat d) + -k (x + z) = ν.1 • (1 : Mat d) + (k (x + z)).transpose
    rw [hk]

private theorem blocksetup_ae_energy_eq {d : ℕ} {Q : Set (Vec d)} (ν s : ℝ)
    {f g : Vec d → Vec d} (he : f =ᵐ[volume.restrict Q] g) :
    Energy.blockNormalizedEnergy ν s Q f = Energy.blockNormalizedEnergy ν s Q g := by
  unfold Common.blockNormalizedEnergy normalizedL2On volumeAverage
  have hint : (∫ x in Q, ‖HilbertVec.ofVec (f x)‖ ^ 2) =
      ∫ x in Q, ‖HilbertVec.ofVec (g x)‖ ^ 2 :=
    integral_congr_ae (he.mono fun x hx => congrArg (fun v => ‖HilbertVec.ofVec v‖ ^ 2) hx)
  rw [hint]

private theorem blocksetup_recover_harmonic_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {k : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : Blocks.IsStationarySkewField P k ρ)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (e z : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hF : Grad.IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F) :
    let Q := openCube z ((3 : ℝ) ^ (m + 2))
    ∃ u : ShellSequence d → H1Function Q,
      @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2) ∧
      ∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω) ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + k ω x) Q (u ω) 0 := by
  intro Q
  have hdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hmeas : Measurable (Function.uncurry (fun ω x =>
      HilbertVec.ofVec (Energy.blockGradientRealization e F ω x))) := by
    have hgF := Grad.measurable_shellRealization (Lp.stronglyMeasurable F).measurable
    have H := measurable_const (a := HilbertVec.ofVec e) |>.add hgF
    convert H using 1
    funext p
    obtain ⟨ω, x⟩ := p
    change HilbertVec.ofVec (e + (Grad.shellRealization F ω x).toVec) =
      HilbertVec.ofVec e + Grad.shellRealization F ω x
    exact ((HilbertVec.ofVecL d).map_add _ _).trans
      (congrArg (HilbertVec.ofVec e + ·) (HilbertVec.ofVec_toVec _))
  obtain ⟨u, huL, hu⟩ := exists_blocksetup_measurable_potential hdom hmeas
  refine ⟨u, huL, ?_⟩
  filter_upwards [blocksetup_ae_harmonic_potential hP hk ν e F hF] with ω hω
  obtain ⟨⟨w, hw⟩, hweak⟩ := hω z (m + 2)
  exact ⟨hu ω w hw, hweak _ (hu ω w hw)⟩

end SpontaneousStochasticity.Blocksetup
