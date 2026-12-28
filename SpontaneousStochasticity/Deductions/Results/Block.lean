module

public import SpontaneousStochasticity.Deductions.Results.Stationary
public import SpontaneousStochasticity.Deductions.Riesz.Main
public import SpontaneousStochasticity.Deductions.Mollified.Main
public import SpontaneousStochasticity.Deductions.Trace.Main
public import SpontaneousStochasticity.BlockExpansion.Assembly
public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Main
public import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Main
public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Main
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Main
public import SpontaneousStochasticity.BlockExpansion.CutoffFields.Main
public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Main
public import SpontaneousStochasticity.BlockExpansion.FourthMoment.Main
public import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Caccioppoli
public import SpontaneousStochasticity.BlockExpansion.LocalAnalysis.Main
public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Main
public import SpontaneousStochasticity.BlockExpansion.Localization.Main
public import SpontaneousStochasticity.BlockExpansion.LocalPairing.Main
public import SpontaneousStochasticity.BlockExpansion.LocalSums.Main
public import SpontaneousStochasticity.BlockExpansion.Matrix.Main
public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Main
public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Viscosity
public import SpontaneousStochasticity.BlockExpansion.ShellBounds.Main
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
public import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified

public import SpontaneousStochasticity.BlockExpansion.Stationary.Projection
public import SpontaneousStochasticity.BlockExpansion.Variation.First
public import SpontaneousStochasticity.BlockExpansion.Variation.Main

/-! # Adding a block of shells -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open BlockExpansion

/-- Lemma 4.4: stationary projection estimates. -/
theorem stationaryRiesz : stationaryRieszStmt := Riesz.stationaryRiesz

/-- Lemma 4.7: cutoff estimates. -/
theorem cutoffFields : cutoffFieldsStmt := BlockExpansion.cutoffFields

/-- The local cutoff Caccioppoli estimate. -/
theorem cutoffCaccioppoli : cutoffCaccioppoliStmt := BlockExpansion.cutoffCaccioppoli

/-- Lemma 4.5: moments of a block of shells. -/
theorem shellMoments : shellMomentsStmt := BlockExpansion.shellMoments

/-- The smooth skew convolution estimate. -/
theorem smoothSkew : smoothSkewStmt := BlockExpansion.smoothSkew

/-- Lemma 5.2: moments of sums over cells with finite range of dependence. -/
theorem localSums : localSumsStmt := BlockExpansion.localSums

/-- Lemma 4.13: local regularity. -/
theorem localRegularity : localEstimatesStmt := localEstimates cutoffFields cutoffCaccioppoli

/-- Lemma 4.14: below-cutoff estimates. -/
theorem belowCutoffRegularity : belowCutoffStmt := belowCutoff stationaryGradients cutoffFields

/-- Lemma 4.15: mollified stationary gradients. -/
theorem mollifiedGradients : mollifiedGradientStmt :=
  Mollified.mollifiedGradient stationaryGradients stationaryRiesz localRegularity

/-- Lemma 4.16: fourth moments of the pairing. -/
theorem localPairing : pairingStmt := pairing cutoffFields cutoffCaccioppoli

/-- Proposition 5.1: projected gradient differences. -/
theorem difference : projectedDifferenceStmt :=
  Mollified.projectedDifference stationaryGradients stationaryRiesz localRegularity shellMoments
    belowCutoffRegularity smoothSkew

/-- Proposition 5.1: first variation. -/
theorem variation : firstVariationStmt :=
  firstVariation difference stationaryRiesz shellMoments localRegularity
    belowCutoffRegularity mollifiedGradients smoothSkew

/-- Proposition 5.1: second-order remainder. -/
theorem secondOrder : remainderStmt :=
  remainder difference stationaryRiesz shellMoments localRegularity
    belowCutoffRegularity mollifiedGradients smoothSkew

/-- Proposition 5.1: averaged equation. -/
theorem averagedEquation : conditionalEquationStmt :=
  conditionalEquation belowCutoffRegularity shellMoments smoothSkew difference variation secondOrder

/-- Proposition 5.1: averaged gradient. -/
theorem averagedGradient : conditionalGradientStmt :=
  conditionalGradient averagedEquation difference variation stationaryGradients stationaryRiesz
    shellMoments smoothSkew localRegularity

/-- Proposition 5.1: expansion of the block pairing. -/
theorem expansionPairing : expansionPairingStmt :=
  BlockExpansion.expansionPairing stationaryGradients belowCutoffRegularity localPairing difference
    variation secondOrder averagedEquation averagedGradient

/-- Proposition 5.1: adding shells. -/
theorem addingBlock : addingShellsStmt :=
  addingShells expansionPairing

/-- Proposition 5.3: localization of the pairing. -/
theorem localization : localizationStmt := BlockExpansion.localization smoothSkew localPairing

/-- Proposition 5.3: affine comparison on a group of cells. -/
theorem affineGroup : affineGroupStmt :=
  BlockExpansion.affineGroup shellMoments cutoffFields smoothSkew cutoffCaccioppoli localRegularity

/-- Proposition 5.3: pairing across a block. -/
theorem pairingAcrossBlock : localBlockStmt :=
  Trace.pairingAcrossBlock dirichlet_stationary_pairing_average cutoffFields localRegularity
    belowCutoffRegularity mollifiedGradients localPairing localSums
    localization affineGroup
    shellMoments smoothSkew

/-- Proposition 2.4: coupled contraction. -/
theorem blockContraction : Interfaces.Contract.contractionStmt :=
  BlockExpansion.contractionStmt addingBlock pairingAcrossBlock

end SpontaneousStochasticity.Deductions.Results
