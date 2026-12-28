module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Deductions.InterfacesSelection
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.PathResults.FreeResponse.Average
import SpontaneousStochasticity.PathResults.FreeResponse.Data
import SpontaneousStochasticity.PathResults.ExitGrid.Events
import SpontaneousStochasticity.PathResults.ExitGrid.Main
public import SpontaneousStochasticity.Interfaces.Tailroot
public import SpontaneousStochasticity.Interfaces.Chain
public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Interfaces.Diffroot
import SpontaneousStochasticity.DiffusivityTheorem.Root
import SpontaneousStochasticity.BlockExpansion.Main
import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.CutoffAdmission
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Fixed.EllipticityMoment
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Defect.Transpose
import SpontaneousStochasticity.Interfaces.Iterate
import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Iterate.BlockCount
import SpontaneousStochasticity.ABKHomogenization.ActiveScale
import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Iterate.Ratio
import Mathlib.Tactic.Linarith
import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Pairing.HolderBounds
import SpontaneousStochasticity.Iterate.HalfOrder
import Homogenization.Book.Ch03.Definitions
import Homogenization.Besov.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Homogenization.Sobolev.Foundations.PoincareLpIntegral
import SpontaneousStochasticity.FractionalCaccioppoli.RateBase
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import SpontaneousStochasticity.Pairing.ObjectiveBound
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Iterate.SensitivityBase
import Mathlib.Analysis.Complex.ExponentialBounds
import SpontaneousStochasticity.UniformRates.Main
import SpontaneousStochasticity.UniformRates.Assembly
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Interfaces.Chain
import SpontaneousStochasticity.TailsTheorem.Scale
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import Mathlib.Topology.Algebra.Order.Field
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Chain.Annealed
import Mathlib.Algebra.Order.Archimedean.Basic
import SpontaneousStochasticity.TailsTheorem.Quenched
import SpontaneousStochasticity.Interfaces.Exitlimit
import SpontaneousStochasticity.Exitlimit.Centered
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Coverage.Particles.DeterministicRestart
import SpontaneousStochasticity.Coverage.Particles.Transition
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.Compact
import SpontaneousStochasticity.Coverage.Particles.ProductMeasure
import MarkovProcess.Trajectory.StoppingLtTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LeftRightNhds
import SpontaneousStochasticity.PathResults.Containment.Main
import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.PathResults.Assembly.Exits
import SpontaneousStochasticity.PathResults.Diffusive.Comparison
import SpontaneousStochasticity.PathResults.Diffusive.Geometry
import SpontaneousStochasticity.PathResults.Diffusive.Tails
import SpontaneousStochasticity.Sharp.Dyadic.Profile
import SpontaneousStochasticity.Sharp.Dyadic.Rates
import SpontaneousStochasticity.PathResults.Duality.Main
import SpontaneousStochasticity.PathResults.GreenCube.Main
import SpontaneousStochasticity.PathResults.GreenOperator.Main
import SpontaneousStochasticity.PathResults.GreenVariation.Main
import SpontaneousStochasticity.PathResults.HeatImages.Main
import SpontaneousStochasticity.PathResults.LocalizedResponse.Main
import SpontaneousStochasticity.PathResults.Occupation.Main
import SpontaneousStochasticity.PathResults.Pairing.Main
import SpontaneousStochasticity.PathResults.Pointwise.Main
import SpontaneousStochasticity.PathResults.Prescribed.Main
import SpontaneousStochasticity.PathResults.Selection.Main
import SpontaneousStochasticity.PathResults.StoppedLimit.Main
import SpontaneousStochasticity.PathResults.StoppedUniqueness.Main
import SpontaneousStochasticity.PathResults.UnitSource.Main
import SpontaneousStochasticity.PathResults.Weighted.Main

/-! # Deductions from contraction, stopped occupations and the Dirichlet heat comparison -/

public section

namespace SpontaneousStochasticity.Deductions

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open UniformRates TailsTheorem
open scoped ENNReal NNReal

/-- Proposition 2.5, including the joint measurability of its suprema. -/
theorem rates : rateStmt ∧ supremaMeasurableStmt :=
  ⟨uniformRate, suprema⟩

/-- The fixed-data estimate follows at the same exponent by restriction. -/
theorem fixedData : Interfaces.Bilinear.rateIIStmt := rateII_of_rate rates.1

/-- Propositions 2.5 and 7.3 give both operator bounds with a common power. -/
theorem lattice : latticeStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ⟩ := rates.1 d cstar hd hc
  obtain ⟨g, hg, hcap, h⟩ := closedCubeRate d cstar hd hc κ hκ
  exact ⟨κ, hκ, ⟨g, hg, hcap⟩, fun γ hγ => h γ hγ.1 hγ.2⟩

/-- The event of convergence of all finite products is the event of Proposition 7.3. -/
theorem closedEvent (hi : iteratesStmt) : Interfaces.Closed.closedCubeEventExistsStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ, g, h⟩ := lattice d cstar hd hc
  refine ⟨g.1, g.2.1, g.2.2, ?_⟩
  intro γ hg hs P hP
  obtain ⟨E, hm, hp, he, hj⟩ := h γ ⟨hg, hs⟩ P hP
  have hk := hκ.1
  exact ⟨E, hi d hd γ _ (κ / (4 * (d : ℝ))) (by positivity) P E hm hp he hj⟩

open PathResults

section

open PathResults.ExitGrid
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

private theorem selection_of_exits [NeZero d] {B : Set (ShellSequence d)}
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B)
    {a : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hca : c ≤ a)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (hex : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        ∃ E, isSmallViscosityExitEvent hd hg P a m n z E) :
    ∃ A, selectionGrid hd hg P c k B A := by
  choose! E hE using hex
  let A : ExitEvents d := fun m n z => E m n z ∩ B
  have hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z) :=
    fun m n h z hz => restrict_exit_event hB.1 hB.2.1 hca (hE m n h z hz)
  obtain ⟨hm, hp, C, hC⟩ := grid_probability hB.1 hB.2.1 hc hk hA
  exact ⟨A, hB, fun m n h z hz => ⟨inter_subset_right, hA m n h z hz⟩,
    hm, hp, bounds_on_grid hc.1 hk hC hA⟩

/-- Lemma 7.13. One full event gives the explicit path modulus bound on
compact sets and vanishing arrival probability from infinity for both signs.
The rate and least scale gaps are chosen before the shell law. -/
theorem exitsOnGrid (hi : iteratesStmt) (he : Interfaces.Tight.tightnessIStmt) : exitGridStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₁, hg₁, hcap, hclosed⟩ := closedEvent hi d cstar hd hcstar
  obtain ⟨g₂, hexit⟩ := he d hd cstar hcstar
  refine ⟨⟨min g₁ g₂.1, lt_min hg₁ g₂.2.1, (min_le_left _ _).trans hcap⟩, ?_⟩
  intro γ hγ
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hγ.2
  obtain ⟨a, ha, he⟩ := hexit γ ⟨hγ.1, h₂⟩
  have hc : min a 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min ha zero_lt_one, min_le_right _ _⟩
  obtain ⟨k, hk⟩ := exists_gaps d hc.1
  refine ⟨min a 1, k, hc, hk, ?_⟩
  intro P hP
  obtain ⟨B, hB⟩ := hclosed γ hγ.1 h₁ P hP
  exact ⟨B, selection_of_exits hB hc (min_le_left _ _) hk (he P hP)⟩

end

/-- Lemma 7.5. Laws whose killed resolvents converge on cubes have a limit, which is
a Markov family and is determined by its killed resolvents. -/
theorem selectionOfLaws : selectionStmt :=
  Selection.selection (StoppedLimit.stoppedLimit Occupation.occupationMartingale)
    StoppedUniqueness.stoppedUniqueness

/-- Lemma 7.7. The discounted exit from a cube, for every bounded continuous
antisymmetric field. -/
theorem containmentInCubes : containmentStmt :=
  Containment.containment (UnitSource.unitSource UniformRates.cubeRegularity)

/-- Lemma 9.1, comparison at a point. -/
theorem pointwiseHeat : pointwiseComparisonStmt :=
  Pointwise.pointwiseComparison GreenOperator.greenOperator HeatImages.dirichletHeat

/-- Lemma 9.1. The killed semigroup and the heat semigroup in a cube. -/
theorem heatComparison : semigroupComparisonStmt :=
  Pairing.semigroupComparison GreenOperator.greenOperator HeatImages.dirichletHeat pointwiseHeat

/-- Lemma 9.2. The Green operator in a cube. -/
theorem greenInCubes : greenCubeStmt := GreenCube.greenCube GreenOperator.greenOperator

/-- Lemma 9.5. One step between two balls at a prescribed time. -/
theorem prescribedCrossing : prescribedStepStmt :=
  Prescribed.prescribedStep GreenOperator.greenOperator HeatImages.dirichletHeat pointwiseHeat

/-- The change of the Green operator when one shell is reversed (Step 2 of Lemma 9.8). -/
theorem greenChange : greenVariationStmt :=
  GreenVariation.greenVariation greenInCubes GreenOperator.greenOperator

/-- The first assertion of Proposition 2.7 follows by forgetting the extra
regularity of the selected family. -/
theorem conditionalSelection (hs : sampleSelectionStmt) :
    Interfaces.Lpselect.selectionConditionalStmt := by
  intro d hd γ hg j hR hT
  obtain ⟨L, _, hf, hm, _⟩ := hs d hd γ hg j hR hT
  exact ⟨L, hf, hm⟩

/-- Theorem 1.1. Use Proposition 2.7 with the centered exit thresholds and
restrict its measurable family to the sign-invariant event of Proposition 2.9. -/
theorem selectedFamily (hv : viscousLawsStmt) (he : Interfaces.Event.centeredExitEventExistsStmt)
    (hs : Interfaces.Event.selectionPropStmt) (hp : polarEventStmt) :
    Interfaces.Selectroot.selectionStmt := by
  intro d hd cstar hc
  obtain ⟨c, C, δ, reg, C₀, ε, g, hc', hC, _, hE⟩ := he d hd cstar hc
  obtain ⟨_, a, _, hS⟩ := hs.2 d hd cstar hc c C hc' hC
  obtain ⟨b, hB⟩ := hp d hd cstar hc
  refine ⟨⟨min g.1 (min a.1 b.1), lt_min g.2.1 (lt_min a.2.1 b.2.1),
    (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ hγ P hP
  obtain ⟨hg, hab⟩ := le_min_iff.mp hγ.2
  obtain ⟨ha, hb⟩ := le_min_iff.mp hab
  have he' := hE γ ⟨hγ.1, hg⟩ P hP
  obtain ⟨A, hA, _, L, _, _, _, ⟨hx, hlim, hK⟩, _, hm⟩ :=
    hS γ ⟨hγ.1, ha⟩ P hP δ reg C₀ ε (fun m i => (he' m i).1) (fun m i => (he' m i).2.1)
  obtain ⟨B, hBA, hsign, hmeas, hfull, hpol⟩ := hB γ ⟨hγ.1, hb⟩ P hP A hA L hlim
  let e : B → A := fun j => ⟨j.1, hBA j.2⟩
  have em : Measurable e := measurable_subtype_coe.subtype_mk
  let hg' : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hg.trans g.2.2⟩
  refine ⟨Viscous.livePathLawFor hd hg', fun j ν => ((hv.2 d hd γ hg' ν).2 j).1,
    B, hBA.trans hA, fun j => L (e j), ⟨hsign, hmeas, hfull, fun j => hlim.2.2.2 (e j)⟩,
    hm.comp ((em.comp measurable_fst).prodMk measurable_snd), fun j => ?_⟩
  exact ⟨(hx (e j)).1, (hx (e j)).2, hK (e j), hpol (e j) j.2⟩

end SpontaneousStochasticity.Deductions
