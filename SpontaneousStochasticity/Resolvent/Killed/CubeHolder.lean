module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
public import Homogenization.Sobolev.Foundations.AxisCube
import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Homogenization.Sobolev.Foundations.AxisCube
import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryClosedCubeRepresentative
import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionGeometry
import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddPackagingCore
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerTransportNorms
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryReflectionChain
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.PotentialSolenoidalL2
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryOddPairing
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryReflectedCoeff
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicityTransferFace
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepPartialReflection
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderSchauderBall
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.ContinuousCoeffResolvent

/-!
# Half-Hölder regularity on the closed cube

Use a common cover for all translates and all streams with a prescribed
seminorm bound, and glue the continuous representatives on the patches.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem killed_norm_ae_le_linf {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f ⊤ μ) :
    ∀ᵐ y ∂μ, ‖f y‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← ofReal_norm] at hy
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hf.eLpNorm_ne_top hy

/-- Extend a continuous skew coefficient measurably by zero off its closed domain. -/
theorem killed_continuous_coeff_extension {K : Set (Vec d)}
    (hK : MeasurableSet K) {k : CoeffField d} (hc : ContinuousOn k K)
    (hs : ∀ y ∈ K, matTranspose (k y) = -k y) :
    ∃ b : CoeffField d, Measurable b ∧ ContinuousOn b K ∧
      (∀ y, matTranspose (b y) = -b y) ∧ Set.EqOn b k K := by
  classical
  let b := K.piecewise k (fun _ => 0)
  have he : Set.EqOn b k K := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  refine ⟨b, hc.measurable_piecewise continuousOn_const hK, hc.congr he, ?_, he⟩
  intro y
  by_cases hy : y ∈ K
  · rw [he hy]
    exact hs y hy
  · have hb : b y = 0 := Set.piecewise_eq_of_notMem _ _ _ hy
    rw [hb]
    simp [matTranspose]

end SpontaneousStochasticity.Resolvent
