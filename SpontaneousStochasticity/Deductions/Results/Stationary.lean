module

import SpontaneousStochasticity.Deductions.Flux.Cutoff
import SpontaneousStochasticity.Deductions.Defect.FiniteRange
public import SpontaneousStochasticity.Deductions.InterfacesSelection
public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Deductions.InterfacesSteps
public import SpontaneousStochasticity.Interfaces.Occupation
public import SpontaneousStochasticity.Interfaces.Defect
public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Coverage.Stationary
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import SpontaneousStochasticity.Deductions.Flux.Main
public import SpontaneousStochasticity.Deductions.Slopes.Main
public import SpontaneousStochasticity.Deductions.Slopes.Ellipticity
public import SpontaneousStochasticity.BlockExpansion.FluxTest.Main
public import SpontaneousStochasticity.Grad.CutoffConductivity
public import SpontaneousStochasticity.Grad.AnnealedAdjoint
public import SpontaneousStochasticity.Affine.OpenCubeExcess
public import SpontaneousStochasticity.Affine.OpenCubeApproximation
public import SpontaneousStochasticity.Deductions.Boundary.Main
public import SpontaneousStochasticity.Diffstat.Viscosity
public import SpontaneousStochasticity.Deductions.Defect.Main
public import SpontaneousStochasticity.Deductions.Mixed.Main
public import SpontaneousStochasticity.Defect.ClassTranspose
public import SpontaneousStochasticity.Shell.Law
public import SpontaneousStochasticity.Dirmean.MixedMean
public import SpontaneousStochasticity.Dirmean.StationaryAverage
public import SpontaneousStochasticity.Interfaces.Dirmean

/-! # Stationary fields and block estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open BlockExpansion Diffstat Filter Grad Homogenization Interfaces.Dirmean MeasureTheory
open scoped ENNReal InnerProductSpace Topology

/-- Lemma 3.1: symmetries and independence. -/
theorem shellLaw : type_of% (@Shell.shell_law) := @Shell.shell_law

/-- Lemma 4.1: stationary weak tests. -/
theorem fluxTest : fluxTestStmt := BlockExpansion.fluxTest

/-- Lemma 4.2: mean response identity. -/
theorem meanDefectResponse : Flux.meanDefectResponseStmt := Flux.meanDefectResponse

/-- Lemma 4.2: convergence of the mean defect at the cutoff for both signs. -/
theorem cutoffDefectLimit : Flux.cutoffDefectLimitStmt := Flux.cutoffDefectLimit

/-- Proposition 4.3: stationary gradients. -/
theorem stationaryGradients : stationaryGradientsStmt :=
  Flux.stationaryGradients fluxTest meanDefectResponse cutoffDefectLimit

/-- Proposition 2.3: positive-viscosity derivative. -/
theorem effectiveDiffusivity_viscosity :
    type_of% (@Diffstat.effectiveDiffusivity_viscosity) :=
  Flux.effectiveDiffusivity_viscosity fluxTest meanDefectResponse cutoffDefectLimit

/-- Proposition 2.3: derivative and energy at one viscosity. -/
theorem effectiveDiffusivity_hasDerivAt_energy :
    type_of% (@Diffstat.effectiveDiffusivity_hasDerivAt_energy) :=
  Flux.effectiveDiffusivity_hasDerivAt_energy fluxTest meanDefectResponse cutoffDefectLimit

/-- Lemma 4.9: harmonic excess and interior energy. -/
theorem affineExcess : Slopes.AffineExcessInput := Affine.exists_openCube_fixed_cutoff_affine_excess

/-- Lemma 4.9: affine Dirichlet energy and decay. -/
theorem affineDirichlet : Slopes.AffineDirichletInput := Affine.exists_openCube_affine_corrector_decay

/-- Proposition 4.8: decay for a general finite-range cutoff, including its transpose. -/
theorem generalDefect : Interfaces.Defect.fcDefectStmt := Deductions.Defect.finiteRangeDefect

/-- Proposition 4.8: decay for retained cutoffs. -/
theorem defect : defectStmt := Deductions.Defect.defect

/-- Mixed stationary energy obtained by polarization. -/
theorem dirichlet_stationary_mixed_mean : type_of% (@Dirmean.dirichlet_stationary_mixed_mean) :=
  Mixed.dirichlet_stationary_mixed_mean stationaryGradients effectiveDiffusivity_hasDerivAt_energy

/-- The spatial mean of the stationary pairing. -/
theorem dirichlet_stationary_pairing_average {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1)
    {ψ : Vec d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : isDirichletCellBump j C ψ) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    let f := fun ω => ν.1 * volumeAverage U
      (fun x => ψ x * vecDot (e + (shellRealization F ω x).toVec) (e' + (shellRealization H ω x).toVec))
    Integrable f P.toMeasure ∧
    (∫ ω, f ω ∂P.toMeasure) =
      (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * ν.1 *
        ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure :=
  Mixed.dirichlet_stationary_pairing_average stationaryGradients
    effectiveDiffusivity_hasDerivAt_energy hP ν m j e e' he he' hC hψ

/-- Proposition 4.10: stationary slopes. -/
theorem fixedCutoff : Interfaces.Fixed.fixedCutoffStmt :=
  Slopes.fixedCutoff fluxTest stationaryGradients generalDefect affineExcess affineDirichlet

/-- Proposition 4.10: cutoff energy. -/
theorem fixedCutoffEnergy : Interfaces.Fixed.fixedCutoffEnergyStmt :=
  Slopes.fixedCutoffEnergy fluxTest stationaryGradients generalDefect affineExcess affineDirichlet

/-- Proposition 3.11: regularity for the flows with a cutoff, with the gap of the grid chosen first.
-/
theorem cutoffRegularity : type_of% (@Boundary.cutoffRegularity) := @Boundary.cutoffRegularity

/-- Proposition 4.8: ellipticity at the first scale above cutoff. -/
theorem fixedCutoffEllipticity : Interfaces.Fixed.fixedCutoffEllipticityStmt :=
  Slopes.fixedCutoffEllipticity generalDefect

end SpontaneousStochasticity.Deductions.Results
