module

import SpontaneousStochasticity.Deductions.Flux.Energy
import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
public import SpontaneousStochasticity.Diffstat.FullGradient
public import SpontaneousStochasticity.Grad.AffineRealization
public import SpontaneousStochasticity.Grad.StationaryExistence
public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Grad.CutoffConductivity
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Stationary cutoff gradients and their mean fluxes -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary correction in the full shell potential space is uniquely determined
as an L² class. -/
theorem existsUnique_stationaryCorrection (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    ∃! F : ShellGradientL2 P,
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F :=
  Deductions.Flux.existsUnique_stationaryCorrection BlockExpansion.fluxTest hP hκ ν e

/-- The correction for a fixed stationary skew field and positive viscosity. -/
noncomputable def stationaryCorrection (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) : ShellGradientL2 P :=
  (existsUnique_stationaryCorrection hP hκ ν e).exists.choose

/-- Characterization of the canonical correction by the stationary equation. -/
theorem stationaryCorrection_spec (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e
      (stationaryCorrection hP hκ ν e) :=
  (existsUnique_stationaryCorrection hP hκ ν e).exists.choose_spec

end SpontaneousStochasticity.Diffstat
