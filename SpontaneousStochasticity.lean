module


public import SpontaneousStochasticity.Statements.AnchoredStreamConvergence
public import SpontaneousStochasticity.Statements.AnomalousDissipation
public import SpontaneousStochasticity.Statements.ExistsUniqueViscousPathFamily
public import SpontaneousStochasticity.Statements.Gaussian.ExistsShellLaw
public import SpontaneousStochasticity.Statements.Gaussian.ExistsUniqueGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Gaussian.IsGaussianZeroShellLawGaussianZeroShellLaw
public import SpontaneousStochasticity.Statements.Gaussian.ShellLawGaussianShellLaw
public import SpontaneousStochasticity.Statements.GeneratorDomainRegularity
public import SpontaneousStochasticity.Statements.InviscidEffectiveDiffusivity
public import SpontaneousStochasticity.Statements.OmegaRegProperties
public import SpontaneousStochasticity.Statements.PotentialCurrentPathLaw
public import SpontaneousStochasticity.Statements.QuenchedPathSelection
public import SpontaneousStochasticity.Statements.SpreadingAtFixedTime
public import SpontaneousStochasticity.Statements.TailsAtFixedTime
public import SpontaneousStochasticity.Statements.ViscousPathFamilyProperties
public import SpontaneousStochasticity.Statements.Yaglom.IsCurrentPairUnique
public import SpontaneousStochasticity.Statements.Yaglom.TwoPointBalance
public import SpontaneousStochasticity.Statements.Yaglom.YaglomGlobal
public import SpontaneousStochasticity.Statements.Yaglom.YaglomLocal
public import SpontaneousStochasticity.Statements.Yaglom.YaglomMass

/-! # Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows

The main theorems of the paper. Each is stated in its own file in `SpontaneousStochasticity/Statements`; the
definitions which the statements use are in `SpontaneousStochasticity/Statements/Defs`.

* Theorem 1.1, selection: `quenchedPathSelection`
* Theorem 1.2, spreading at a fixed time: `spreadingAtFixedTime`
* Theorem 1.3, tails: `tailsAtFixedTime`
* Theorem 1.4, anomalous dissipation: `anomalousDissipation`
* Theorem 1.5, Yaglom's law: `Yaglom.yaglomGlobal`
* Theorem 1.6, the effective diffusivity as the viscosity vanishes: `inviscidEffectiveDiffusivity`
* Theorem 1.7, potentials, currents and path laws: `potentialCurrentPathLaw`
* Theorem 1.8, the domain of the generator: `generatorDomainRegularity`

The other theorems concern the flow itself (`omegaReg_properties`, `anchoredStream_tendstoLocallyUniformly`), the
diffusions at positive viscosity (`existsUniqueViscousPathFamily`, `viscousPathFamily_properties`), the Gaussian example
(`Gaussian.exists_shellLaw` and the results it uses) and the local forms of Yaglom's law (`Yaglom.twoPointBalance`,
`Yaglom.yaglomLocal`, `Yaglom.yaglomMass`, `Yaglom.isCurrentPair_unique`). -/
