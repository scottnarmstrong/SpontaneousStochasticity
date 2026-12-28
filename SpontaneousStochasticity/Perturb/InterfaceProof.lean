module

public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Algebra.Order.Round
import SpontaneousStochasticity.CutoffRegularity.LocalDepth
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Depth.Measurable
import SpontaneousStochasticity.Depth.Sublevel
import SpontaneousStochasticity.CutoffRegularity.Translation
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransport
import Homogenization.Book.Ch01.Theorems.NormScaling
import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable
import Mathlib.Data.ENat.Lattice
import Algsuperdiff.Assumptions.ShellField.J2Observable
import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Viscous.Data.Freezing
import SpontaneousStochasticity.Statements.Defs.OmegaReg
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Interfaces.Common
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Blocks.RetainedSums
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import Algsuperdiff.Section5.Support.FieldSolutionMap
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationInterior
import SpontaneousStochasticity.Perturb.DivergenceBound
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderSchauderBall
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Perturb.SkewDivergence
import SpontaneousStochasticity.Composite.ScalarComparison

/-! # The interfaces for skew perturbations -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Interfaces.Perturb
open scoped ENNReal

/-- Lemma 4.11: the divergence of a skew matrix field as a load. -/
theorem skewDivergenceStmt_holds : skewDivergenceStmt := by
  intro d U hU H h hskew c w divH
  obtain ⟨_, hU, hUb, _⟩ := hU
  refine ⟨fun φ => perturb_skew_divergence_integral hU hUb H hskew c w φ, ?_⟩
  intro A F hA hF
  exact perturb_skew_divergence hU hUb H hskew c w A F hA hF

end SpontaneousStochasticity.Perturb
