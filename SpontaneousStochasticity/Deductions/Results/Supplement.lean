module

public import SpontaneousStochasticity.Deductions.Results.Domain
public import SpontaneousStochasticity.Deductions.Results.FixedTime
public import SpontaneousStochasticity.Deductions.Spectral.Main
public import SpontaneousStochasticity.Deductions.Riesz.Main
public import SpontaneousStochasticity.Deductions.Trace.Uniform
public import SpontaneousStochasticity.Diffres.Viscosity
public import SpontaneousStochasticity.Deductions.Slopes.Ellipticity
public import SpontaneousStochasticity.Deductions.Relaxation.Equality

/-! # Additional forms of the operator and path estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open BlockExpansion UniformRates Homogenization MeasureTheory

/-- Lemma 3.3: spectral formula for a translation generator. -/
theorem unitarySpectralApply_generator : type_of% (@Spectral.unitarySpectralApply_generator) :=
  @Spectral.unitarySpectralApply_generator

/-- Lemma 3.3: spectral formula on the shell probability space. -/
theorem shellSpectralApply_generator : type_of% (@Spectral.shellSpectralApply_generator) :=
  @Spectral.shellSpectralApply_generator

/-- Lemma 4.4: the estimate at a finite order after the mean is subtracted. -/
theorem stationaryRieszPrintedStmt_holds : Riesz.stationaryRieszPrintedStmt :=
  Riesz.stationaryRieszPrintedStmt_holds

/-- Lemma 4.4: the estimate for the stationary projection. -/
theorem printedProjection : type_of% (@Riesz.printedProjection) :=
  @Riesz.printedProjection

/-- Proposition 5.3: the cell matrix and its fluctuation estimate. -/
theorem matrixSum : matrixSumStmt :=
  Trace.matrixSum dirichlet_stationary_pairing_average cutoffFields localRegularity
    belowCutoffRegularity mollifiedGradients localPairing localSums

/-- Proposition 5.3: a common uniform affine multiplier. -/
theorem traceUniform : type_of% (fun {d : ℕ} {cstar : ℝ} =>
    @Trace.uniform d cstar cutoffFields localRegularity) :=
  fun {_ _} => Trace.uniform cutoffFields localRegularity

/-- Proposition 2.5: summation of the gradient pairing over the cells. -/
theorem gradientRate : gradientRateStmt :=
  Local.gradientRate diffusivityScaling UniformRates.whitneyPartition whitneyCell

/-- Proposition 2.5: viscosity integration. -/
theorem viscosityRate : viscosityRateStmt :=
  Local.viscosityRate @Resolvent.killedSkewResolventL2_twoViscosity

/-- Proposition 2.5: the same rate on fixed loads. -/
theorem fixedData : Interfaces.Bilinear.rateIIStmt :=
  UniformRates.rateII_of_rate uniformRate

/-- Proposition 2.3: differentiation of the killed resolvent. -/
theorem killedResolvent_viscosity_on_OmegaReg :
    type_of% (@Diffres.killedResolvent_viscosity_on_OmegaReg) :=
  @Diffres.killedResolvent_viscosity_on_OmegaReg

/-- Lemma 9.6: the comparison chain. -/
theorem chainComparison : type_of% (@Chain.chainComparison) := @Chain.chainComparison

/-- Completing the square at positive viscosity. -/
theorem squareIdentity : type_of% (fun {d : ℕ} {γ : ℝ} =>
    @Trials.squareIdentity d γ loadsResiduals) :=
  fun {_ _} => @Trials.squareIdentity _ _ loadsResiduals

/-- The equality case of the positive-viscosity energy. -/
theorem energyEquality : type_of% (fun {d : ℕ} {γ : ℝ} =>
    @Trials.energyEquality d γ loadsResiduals) :=
  fun {_ _} => @Trials.energyEquality _ _ loadsResiduals

end SpontaneousStochasticity.Deductions.Results
