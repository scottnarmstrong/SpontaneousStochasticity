module

public import SpontaneousStochasticity.Pathtest.Tests
public import MarkovProcess.Semigroup.PositiveShift
import SpontaneousStochasticity.Pathtest.Tests
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.PNat.Basic
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Integral.Prod
import MarkovProcess
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SpontaneousStochasticity.Statements.Defs.OpenCube
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-! # Viscous path tests with positive shifts -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Pathtest
open scoped BoundedContinuousFunction

variable {d k : ℕ}

/-- Restrict bounded continuous data along the inclusion of a subset. -/
@[expose] def restrictBCF (U : Set (Vec d)) (f : Vec d →ᵇ ℝ) : U →ᵇ ℝ :=
  f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩

/-- The landed killed test applied to the restrictions of ambient data. -/
noncomputable abbrev viscousPathTest (U : Set (Vec d)) (lam : Fin k → PositiveShift)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) : ℝ :=
  killedPathTest U (fun i ↦ lam i) (fun i ↦ restrictBCF U (f i)) w

theorem measurable_viscousPathTest {U : Set (Vec d)} (hU : IsOpen U)
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) :
    Measurable (viscousPathTest U lam f) :=
  measurable_killedPathTest hU _ _

end SpontaneousStochasticity.Viscous
