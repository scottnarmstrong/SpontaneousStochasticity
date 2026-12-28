module

public import SpontaneousStochasticity.PathResults.Interfaces.FixedTime
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Green.Moving
import SpontaneousStochasticity.Sharp.Green.Stopped
import SpontaneousStochasticity.Sharp.Green.Occupation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.Sharp.Green.Curves
import SpontaneousStochasticity.Sharp.Green.Duality
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import SpontaneousStochasticity.Sharp.Heat.Clock
import SpontaneousStochasticity.Sharp.Heat.LaplacianBounds
import SpontaneousStochasticity.Sharp.Heat.Bounds
import SpontaneousStochasticity.Sharp.Heat.Translation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SpontaneousStochasticity.Sharp.Heat.ProductBounds
import SpontaneousStochasticity.Sharp.Heat.Comparison
import SpontaneousStochasticity.Sharp.Heat.Geometry
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Sharp.Heat.Coordinates
import SpontaneousStochasticity.Sharp.Heat.Tails
import SpontaneousStochasticity.Sharp.Heat.Generator
import SpontaneousStochasticity.Sharp.Heat.Cutoffs
import SpontaneousStochasticity.Sharp.Heat.Product
import SpontaneousStochasticity.Sharp.Heat.Smoothing
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Brown.Mollification
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Scale.WeakTransport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.H1.Translation
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Sharp.Elliptic.Comparison
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Sharp.Elliptic.Event
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Sharp.Elliptic.Regularity
import SpontaneousStochasticity.Sharp.Elliptic.Pairing
import SpontaneousStochasticity.Sharp.Elliptic.WaveBounds
import SpontaneousStochasticity.Sharp.Elliptic.Variation
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds
import SpontaneousStochasticity.LocalBlock.DirichletSplit
import SpontaneousStochasticity.Brown.Dirichlet
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Sharp.Elliptic.Parameters
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw
import SpontaneousStochasticity.Sharp.Spectrum.Band
import SpontaneousStochasticity.Sharp.Spectrum.SpectralMoments
import SpontaneousStochasticity.Sharp.Spectrum.Moments
import Mathlib.Analysis.Convex.Integral
import Homogenization.Sobolev.Fractional.ConvexApproxGagliardoSmoothing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import SpontaneousStochasticity.Sharp.Flip.Scale
import SpontaneousStochasticity.Sharp.Flip.Detector
import SpontaneousStochasticity.Sharp.Flip.Density
import SpontaneousStochasticity.Sharp.Flip.Waves
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import Mathlib.MeasureTheory.Group.Integral
import Algsuperdiff.Section5.Support.AuxiliaryScale
import SpontaneousStochasticity.Threshold.Tails
import SpontaneousStochasticity.Threshold.Moments
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.Admissible
import SpontaneousStochasticity.Goodexit.Scales
import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Algsuperdiff.Section5.Support.DisplacementScale
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Sharp.Flip.MeasurablePairing
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Sharp.Flip.Tails
import SpontaneousStochasticity.Sharp.Flip.DensityDerivatives
import SpontaneousStochasticity.Gauss.Asymptotics
import SpontaneousStochasticity.Sharp.Dyadic.Rates
import SpontaneousStochasticity.Sharp.Dyadic.Scales
import SpontaneousStochasticity.Sharp.Dyadic.Grid
import SpontaneousStochasticity.Sharp.Dyadic.Profile
import SpontaneousStochasticity.Sharp.Dyadic.Mass
import SpontaneousStochasticity.Sharp.Dyadic.Gaussian
import SpontaneousStochasticity.Sharp.Dyadic.Restart
import SpontaneousStochasticity.Sharp.Dyadic.Telescope
import SpontaneousStochasticity.Gauss.Observations
import SpontaneousStochasticity.Gauss.Scales
import SpontaneousStochasticity.Gauss.Selection
import SpontaneousStochasticity.Gauss.SmallBalls
import SpontaneousStochasticity.Fit.Measurability
import SpontaneousStochasticity.Fit.MatchedGaussian
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The two fixed-time propositions and a weighted spectral lower bound -/

public section

namespace SpontaneousStochasticity.PathResults

open Filter Homogenization MarkovProcess MeasureTheory Set
open Gauss Viscous Sharp Sharp.Spectrum TranslationSpectral
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ cstar : ℝ}

private theorem fit_bounds (μ : ProbabilityMeasure (Vec d)) :
    0 ≤ gaussianFitDistance μ ∧ gaussianFitDistance μ ≤ boundedLipschitzDist μ (normal d) := by
  unfold gaussianFitDistance
  let S : Set ℝ := {v | ∃ (a : Vec d) (B : Mat d) (hB : B.PosSemidef),
    v = boundedLipschitzDist μ (gaussianLaw a B hB)}
  have hm : boundedLipschitzDist μ (normal d) ∈ S :=
    ⟨0, Matrix.diagonal (fun _ => 2), Matrix.PosSemidef.diagonal (fun _ => by norm_num), rfl⟩
  have hl : ∀ v ∈ S, 0 ≤ v := by
    rintro _ ⟨a, B, hB, rfl⟩
    exact Fit.fit_boundedLipschitzDist_nonneg _ _
  exact ⟨le_csInf ⟨_, hm⟩ hl, csInf_le ⟨0, hl⟩ hm⟩

private theorem measurable_rescale (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) :
    @Measurable _ _ (borel (PathLaw d)) (borel (ProbabilityMeasure (Vec d)))
      (rescaledTimeLaw hg hc t ht) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  exact (ProbabilityMeasure.continuous_map
    ((ContinuousPath.continuous_eval (alpha := Vec d) t).const_smul
      (inviscidSpreadingLength hg hc t)⁻¹)).measurable

section Selection

variable (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar)
  {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
  {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
  (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hA L)
  (t : ℝ≥0) (ht : 0 < t) (m : ℤ)

include hL in
private theorem limit_event {p b : ℝ}
    (hv : ∀ ν : Ioi (0 : ℝ), ν.1 ≤ Real.rpow 3 (γ * m) →
      ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
        MeasurableSet E ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure E ∧
        ∀ j, ∀ hj : j ∈ E,
          boundedLipschitzDist (rescaledTimeLaw hg hc t ht
            (livePathLawFor hd hg ⟨j, hE hj⟩ ν 0)) (normal d) ≤ b) :
    ∃ G : Set (ShellSequence d), ∃ hG : G ⊆ A,
      MeasurableSet G ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure G ∧
      ∀ j, ∀ hj : j ∈ G,
        boundedLipschitzDist (rescaledTimeLaw hg hc t ht (L ⟨j, hG hj⟩ 0)) (normal d) ≤ b := by
  classical
  choose E hreg hEm hEp hE using fun n =>
    hv (gaussianDyadicViscosity γ m n) (gaussianDyadicViscosity_le γ m n)
  obtain ⟨hG, hprob⟩ := gaussian_measure_frequently P A hL.2.1 hL.2.2.1 E hEm _ hEp
  refine ⟨A ∩ {j | ∃ᶠ n in atTop, j ∈ E n}, inter_subset_left, hG, hprob, ?_⟩
  intro j hj
  apply gaussian_boundedLipschitzDist_le_of_frequently
    (gaussian_rescaledTimeLaw_tendsto hg hc t ht m hL ⟨j, hj.1⟩ 0)
  exact hj.2.mono fun n hn => hE n j hn

include hL in
private theorem limit_detector (i : Fin d) (hcont : Continuous (detector i))
    (hdet : ∀ μ, detector i μ ∈ Icc (0 : ℝ) 1 ∧ detector i μ ≤ 10 * gaussianFitDistance μ)
    {b : ℝ}
    (hv : ∀ ν : Ioi (0 : ℝ), ν.1 ≤ Real.rpow 3 (γ * m) →
      b ≤ ∫ j : A, detector i (rescaledTimeLaw hg hc t ht
        (livePathLawFor hd hg ⟨j.1, hA j.2⟩ ν 0))
        ∂(P.toMeasure.comap ((↑) : A → ShellSequence d))) :
    b ≤ ∫ j : A, detector i (rescaledTimeLaw hg hc t ht (L j 0))
      ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let : IsProbabilityMeasure μ := by
    constructor
    rw [comap_subtype_coe_apply hL.2.1, image_univ, Subtype.range_coe, hL.2.2.1]
  let F (n : ℕ) (j : A) := detector i (rescaledTimeLaw hg hc t ht
    (livePathLawFor hd hg ⟨j.1, hA j.2⟩ (gaussianDyadicViscosity γ m n) 0))
  have hm (n : ℕ) : Measurable (F n) := by
    let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
    let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
    have hj : Measurable (fun j : A => (⟨j.1, hA j.2⟩ : OmegaReg d γ)) :=
      measurable_subtype_coe.subtype_mk
    exact hcont.measurable.comp ((measurable_rescale hg hc t ht).comp
      ((measurable_uncurry_viscousPathLaw hd hg (gaussianDyadicViscosity γ m n)).comp
        (hj.prodMk measurable_const)))
  have hb (n : ℕ) : ∀ᵐ j ∂μ, ‖F n j‖ ≤ (1 : ℝ) := by
    filter_upwards with j
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg (hdet _).1.1).le.trans (hdet _).1.2
  have htend : ∀ᵐ j ∂μ, Tendsto (fun n => F n j) atTop
      (𝓝 (detector i (rescaledTimeLaw hg hc t ht (L j 0)))) :=
    Eventually.of_forall fun j => hcont.continuousAt.tendsto.comp
      (gaussian_rescaledTimeLaw_tendsto hg hc t ht m hL j 0)
  exact ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _) hb htend)
    (Eventually.of_forall fun n => hv _ (gaussianDyadicViscosity_le γ m n))

end Selection

/-- Lemma 9.7. The spectral mass in a bounded band gives the lower bound
after Gaussian damping. -/
theorem shellVelocity : shellVelocityStmt := by
  intro d hd
  have hd' : 1 ≤ d := by omega
  have : 0 < (d : ℝ) := by exact_mod_cast hd'
  refine ⟨((d : ℝ) * (12 * 4)) ^ 4, by positivity, ?_⟩
  intro cstar hc
  obtain ⟨K, v, hK, hv, hband⟩ := drift_band_lower d hd cstar hc
  let a := Real.exp (-18 * K ^ 2)
  have ha : 0 < a := Real.exp_pos _
  refine ⟨a * v, mul_pos ha hv, ?_⟩
  intro γ P hP i f μ w
  obtain ⟨hf, hb⟩ := drift_moment hP hd' (n := 4) (by norm_num) 0 i
  have hξ : Integrable (fun ξ => (ξ i)^2) μ := (spectral_drift_coordinate_moment hP hd' i i).1
  have hw (ξ) : 0 ≤ w ξ := by unfold w; positivity
  have hi : Integrable w μ := by
    refine hξ.mono' (by unfold w; fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw ξ)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
  refine ⟨hf, by simpa using hb, hi, ?_⟩
  apply (mul_le_mul_of_nonneg_left (hband γ P hP i) ha.le).trans
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral hi (Eventually.of_forall hw)
    (s := {ξ | ‖ξ‖ ≤ K}))
  apply setIntegral_mono_on (hξ.const_mul a).integrableOn hi.integrableOn
    (measurableSet_le measurable_norm measurable_const)
  intro ξ hξ'
  change ‖ξ‖ ≤ K at hξ'
  unfold w a
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) hξ' 2) (by norm_num))) (sq_nonneg _)

end SpontaneousStochasticity.PathResults
