module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Deductions.Viscosity.Main
import SpontaneousStochasticity.Deductions.Approximation.Main
import SpontaneousStochasticity.Deductions.Diffusion.Main
import SpontaneousStochasticity.Deductions.Dynkin.Main
import SpontaneousStochasticity.Deductions.Interior.Main
import SpontaneousStochasticity.PathResults.Assembly.Comparison
import SpontaneousStochasticity.PathResults.Containment.Main
import SpontaneousStochasticity.PathResults.UnitSource.Main
import SpontaneousStochasticity.PathResults.Occupation.Main
import SpontaneousStochasticity.PathResults.Selection.Main
import SpontaneousStochasticity.PathResults.StoppedLimit.Main
import SpontaneousStochasticity.PathResults.StoppedUniqueness.Main
import SpontaneousStochasticity.UniformRates.Continuity.Main
import SpontaneousStochasticity.UniformRates.Oscillation.Main
import SpontaneousStochasticity.UniformRates.LevelEnergy.Main

/-! # Viscous path laws from smooth stochastic differential equations -/

public section

namespace SpontaneousStochasticity.Viscous

open Deductions PathResults UniformRates

/-- Proposition 7.8. Smooth diffusions converge to the unique family
characterized by the occupations of centered cubes. -/
theorem construction : constructionStmt :=
  let h := cubeHolder (oscillation levelEnergy)
  let m := Occupation.occupationMartingale
  let u := StoppedUniqueness.stoppedUniqueness
  Deductions.Viscosity.construction Approximation.smoothApproximation Diffusion.smoothDiffusions
    (Interior.smoothKilled Dynkin.dynkin h)
    (Approximation.smoothSelectionData comparison h (Containment.containment (UnitSource.unitSource h)))
    (Selection.selection (StoppedLimit.stoppedLimit m) u) m u

end SpontaneousStochasticity.Viscous
