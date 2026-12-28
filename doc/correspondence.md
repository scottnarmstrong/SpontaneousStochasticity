# Correspondence between the paper and the Lean proof

The table lists all numbered results of the [paper](paper.pdf) and the Lean theorems which state them. If a result has several parts, there can be a theorem for each part.

The theorems of the introduction are described in words in [The main theorems](theorems.md). The places where the Lean proof is not written in the same way as the paper are listed in [Differences](differences.md).

## Section 1

| Result | Title | Lean |
|---|---|---|
| Theorem 1.1 | Quenched path selection and spontaneous stochasticity | [`quenchedPathSelection`](../SpontaneousStochasticity/Statements/QuenchedPathSelection.lean) |
| Theorem 1.2 | Spreading at a fixed time | [`spreadingAtFixedTime`](../SpontaneousStochasticity/Statements/SpreadingAtFixedTime.lean) |
| Theorem 1.3 | Tails at a fixed time | [`tailsAtFixedTime`](../SpontaneousStochasticity/Statements/TailsAtFixedTime.lean) |
| Theorem 1.4 | Anomalous dissipation | [`anomalousDissipation`](../SpontaneousStochasticity/Statements/AnomalousDissipation.lean) |
| Theorem 1.5 | Yaglom's law | [`Yaglom.yaglomGlobal`](../SpontaneousStochasticity/Statements/Yaglom/YaglomGlobal.lean) |
| Theorem 1.6 | Inviscid effective diffusivity | [`inviscidEffectiveDiffusivity`](../SpontaneousStochasticity/Statements/InviscidEffectiveDiffusivity.lean) |
| Theorem 1.7 | Potential, current and path law | [`potentialCurrentPathLaw`](../SpontaneousStochasticity/Statements/PotentialCurrentPathLaw.lean) |
| Theorem 1.8 | Regularity of the generator domain | [`generatorDomainRegularity`](../SpontaneousStochasticity/Statements/GeneratorDomainRegularity.lean) |

## Section 2

| Result | Title | Lean |
|---|---|---|
| Proposition 2.1 | Homogenization at every scale | [`ABKHomogenization.homogenization_at_every_scale`](../SpontaneousStochasticity/ABKHomogenization/Homogenization.lean) |
| Proposition 2.2 | Regularity | [`cutoffRegularityAt`](../SpontaneousStochasticity/Deductions/Results/Domain.lean) |
| Proposition 2.3 | Derivatives in the viscosity | [`effectiveDiffusivity_viscosity`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean), [`killedResolvent_viscosity_on_OmegaReg`](../SpontaneousStochasticity/Deductions/Results/Supplement.lean) |
| Proposition 2.4 | Coupled contraction | [`blockContraction`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Proposition 2.5 | Vanishing-viscosity rates | [`uniformRate`](../SpontaneousStochasticity/Deductions/Results/Rates.lean) |
| Proposition 2.6 | Tightness | [`tightnessIi`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Proposition 2.7 | Selection | [`selection`](../SpontaneousStochasticity/Deductions/Results/Exact/Selection.lean) |
| Proposition 2.8 | Stopped martingale tests | [`stoppedTestsAlmostSurely`](../SpontaneousStochasticity/Deductions/Results/Exact/Stopped.lean) |
| Proposition 2.9 | Killed resolvents, occupation times and modulus | [`occupationModulus`](../SpontaneousStochasticity/Deductions/Results/Exact/Occupation.lean) |
| Proposition 2.10 | Gaussian approximation at a fixed time | [`gaussianApproximation`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Proposition 2.11 | A lower tail | [`tailsIv`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Proposition 2.12 | Deviation from Gaussian laws | [`deviation`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Proposition 2.13 | Local gradient estimate | [`gradientEstimate`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Corollary 2.14 | Rigidity | [`rigidity`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Proposition 2.15 | Potentials and currents | [`currentsI`](../SpontaneousStochasticity/Deductions/Results/Current.lean), [`relaxedEnergy`](../SpontaneousStochasticity/Deductions/Results/Current.lean), [`equalityOnPaths`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Proposition 2.16 | Resolvent gradients and local dissipation | [`domainProposition`](../SpontaneousStochasticity/Deductions/Results/Domain.lean) |
| Proposition 2.17 | Energy identities | [`dissipation`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean) |
| Proposition 2.18 | Autocorrelation | [`autocorrelation`](../SpontaneousStochasticity/Deductions/Results/Autocorrelation.lean) |

## Section 3

| Result | Title | Lean |
|---|---|---|
| Lemma 3.1 | Symmetries and independence | [`shellLaw`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Proposition 3.2 | The regularity event | [`omegaReg_properties`](../SpontaneousStochasticity/Statements/OmegaRegProperties.lean), [`Modulus.shell_growth`](../SpontaneousStochasticity/Modulus/ShellGrowth.lean), [`cutoffStream_tendstoLocallyUniformly`](../SpontaneousStochasticity/Deductions/Results/StreamSeries.lean), [`anchoredStream_tendstoLocallyUniformly`](../SpontaneousStochasticity/Statements/AnchoredStreamConvergence.lean), [`streamBounds`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 3.3 | The translation group | [`Deductions.Spectral.rescaledMultiplier_mul`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean), [`Deductions.Spectral.rescaledMultiplier_norm_le`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean), [`Deductions.Spectral.rescaledPositiveContraction`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean), [`shellSpectralApply_generator`](../SpontaneousStochasticity/Deductions/Results/Supplement.lean), [`TranslationSpectral.shellSpectralApply_convolution`](../SpontaneousStochasticity/TranslationSpectral/ShellConsequences.lean), [`Deductions.Spectral.rescaledGenerator`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean), [`Deductions.Spectral.rescaledConvolution`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean), [`Deductions.Spectral.rescaledReality`](../SpontaneousStochasticity/Deductions/Spectral/Main.lean) |
| Lemma 3.4 | Killed resolvents | [`Resolvent.killedSkewResolventL2_adjoint`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean), [`Resolvent.killedSkewResolventL2_energy`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean), [`Resolvent.killedSkewResolventL2_nonneg`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean), [`Resolvent.killedSkewResolventL2_domain_mono`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean), [`Resolvent.killedSkewResolventL2_linf`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean), [`Resolvent.killedSkewResolventL2_twoViscosity`](../SpontaneousStochasticity/Resolvent/Killed/BoundedCoefficient.lean) |
| Lemma 3.5 | Comparison of solutions | [`comparison`](../SpontaneousStochasticity/Deductions/Results/Viscous.lean) |
| Lemma 3.6 | Continuity at positive viscosity | [`cubeRegularity`](../SpontaneousStochasticity/Deductions/Results/Viscous.lean) |
| Lemma 3.7 | A Hölder field with given divergence | [`newtonianField`](../SpontaneousStochasticity/Deductions/Results/Rates.lean) |
| Lemma 3.8 | Scaling and size of the effective diffusivity | [`diffusivityScaling`](../SpontaneousStochasticity/Deductions/Results/Rates.lean) |
| Lemma 3.9 | Defect at a fixed threshold | [`DefectTail.signed_cutoff_defect_tail`](../SpontaneousStochasticity/DefectTail/Enlarged.lean) |
| Proposition 3.10 | Exits from cubes | [`cubeExits`](../SpontaneousStochasticity/Deductions/Results/Operators.lean) |
| Proposition 3.11 | The minimal scale separation | [`cutoffRegularity`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |

## Section 4

| Result | Title | Lean |
|---|---|---|
| Lemma 4.1 | Testing stationary fluxes | [`fluxTest`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Lemma 4.2 | The mean defect | [`Grad.shell_annealed_scalar_blocks`](../SpontaneousStochasticity/Grad/AnnealedScalars.lean), [`Grad.shell_annealed_upper_mixed_eq_zero`](../SpontaneousStochasticity/Grad/MeanDefect.lean), [`Grad.shell_annealed_scales_antitone`](../SpontaneousStochasticity/Grad/EffectiveConductivity.lean), [`meanDefectResponse`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean), [`Grad.shell_meanDefect_nonnegative_antitone`](../SpontaneousStochasticity/Grad/MeanDefect.lean), [`Grad.shell_meanDefect_translated`](../SpontaneousStochasticity/Grad/MeanDefect.lean), [`Grad.shell_meanDefect_adjoint`](../SpontaneousStochasticity/Grad/MeanDefect.lean), [`Grad.retainedCutoff_annealed_scalar_limits`](../SpontaneousStochasticity/Grad/CutoffConductivity.lean), [`Grad.shell_effectiveConductivity_limit`](../SpontaneousStochasticity/Grad/EffectiveConductivity.lean), [`cutoffDefectLimit`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Proposition 4.3 | Stationary gradients | [`stationaryGradients`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Lemma 4.4 | The projection onto gradients | [`stationaryRiesz`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 4.5 | Moments of the shells | [`shellMoments`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 4.6 | Elementary properties of the coarse-grained quantities | [`Tiling.tiling_part_i`](../SpontaneousStochasticity/Tiling/PartOne.lean), [`Fixed.fixed_multiscale_defect_transpose`](../SpontaneousStochasticity/Fixed/Depth.lean), [`Tiling.tiling_part_ii`](../SpontaneousStochasticity/Tiling/IndexComparison.lean), [`Tiling.tiling_part_iii`](../SpontaneousStochasticity/Tiling/Ellipticity.lean), [`Composite.cutoff_defect_tiling`](../SpontaneousStochasticity/Composite/DefectTiling.lean) |
| Lemma 4.7 | The cutoff coefficient at its own scale | [`cutoffFields`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Proposition 4.8 | Decay of the defect | [`defect`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Lemma 4.9 | Excess decay on a cube with small defect | [`affineExcess`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean), [`affineDirichlet`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Proposition 4.10 | Energy of the stationary gradients | [`fixedCutoffEnergy`](../SpontaneousStochasticity/Deductions/Results/Stationary.lean) |
| Lemma 4.11 | Skew perturbations as loads | [`Perturb.skewDivergenceStmt_holds`](../SpontaneousStochasticity/Perturb/InterfaceProof.lean) |
| Lemma 4.12 | Radial comparison | [`Radial.exists_radial_cutoff_comparison`](../SpontaneousStochasticity/Radial/Comparison.lean) |
| Lemma 4.13 | Local estimates at the scale of the cutoff | [`localRegularity`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 4.14 | Stationary potentials below the cutoff | [`belowCutoffRegularity`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 4.15 | Mollified stationary gradients | [`mollifiedGradients`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 4.16 | The local pairing | [`localPairing`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |

## Section 5

| Result | Title | Lean |
|---|---|---|
| Proposition 5.1 | Adding a block of shells | [`addingBlock`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Lemma 5.2 | Sums of local random variables | [`localSums`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |
| Proposition 5.3 | The local pairing across a block | [`pairingAcrossBlock`](../SpontaneousStochasticity/Deductions/Results/Block.lean) |

## Section 7

| Result | Title | Lean |
|---|---|---|
| Lemma 7.1 | Scaling of killed resolvents | [`killedScaling`](../SpontaneousStochasticity/Deductions/Results/Operators.lean) |
| Lemma 7.2 | Hölder norm at fixed viscosity | [`UniformRates.holderMoments`](../SpontaneousStochasticity/UniformRates/Dyadic/Moments.lean) |
| Proposition 7.3 | Convergence on closed cubes | [`UniformRates.closedCubeRate`](../SpontaneousStochasticity/UniformRates/Estimates.lean) |
| Lemma 7.4 | Exit times of concentric cubes | [`Exitcont.ae_continuousAt_cube_exitTime_and_stop`](../SpontaneousStochasticity/Exitcont/Continuity.lean) |
| Lemma 7.5 | Selection by stopped resolvents | [`selectionOfLaws`](../SpontaneousStochasticity/Deductions/Results/Viscous.lean) |
| Lemma 7.6 | Duality from occupation functions | [`duality`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Lemma 7.7 | Discounted exits from a cube | [`containment`](../SpontaneousStochasticity/Deductions/Results/Viscous.lean) |
| Proposition 7.8 | The viscous laws | [`viscousLaws`](../SpontaneousStochasticity/Deductions/Results/Viscous.lean) |
| Lemma 7.9 | Covariance of the viscous laws | [`viscousPathLaw_translate`](../SpontaneousStochasticity/Deductions/Results/Operators.lean), [`viscousPathLaw_dilate`](../SpontaneousStochasticity/Deductions/Results/Operators.lean) |
| Proposition 7.10 | Exits of the viscous laws | [`thresholds`](../SpontaneousStochasticity/Deductions/Results/Thresholds.lean) |
| Lemma 7.11 | Tails of the threshold | [`commonThresholds`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Lemma 7.12 | Exits at vanishing viscosity | [`tightnessI`](../SpontaneousStochasticity/Deductions/Results/Exits.lean), [`exitGrid`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Lemma 7.13 | A common exit grid | [`exitGrid`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |

## Section 8

| Result | Title | Lean |
|---|---|---|
| Proposition 8.1 | A common event for selection and exits | [`commonEvent`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Proposition 8.2 | Covariance of the limit family | [`limitCovarianceA`](../SpontaneousStochasticity/Deductions/Results/Operators.lean), [`limitCovarianceB`](../SpontaneousStochasticity/Deductions/Results/Operators.lean), [`limitCovarianceC`](../SpontaneousStochasticity/Deductions/Results/Operators.lean) |
| Corollary 8.3 | Independent particles | [`severalParticles`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean) |
| Lemma 8.4 | The scalar semigroups | [`dissInvariance`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean), [`dissInvarianceIi`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean) |
| Lemma 8.5 | The resolvent on the whole space | [`dissResolvent`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean) |
| Lemma 8.6 | Weighted energy identity | [`weightedEnergy`](../SpontaneousStochasticity/Deductions/Results/Invariance.lean) |

## Section 9

| Result | Title | Lean |
|---|---|---|
| Lemma 9.1 | Comparison of semigroups at a fixed time | [`heatComparison`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean), [`pointwiseHeat`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Lemma 9.2 | Green operators on a cube | [`greenInCubes`](../SpontaneousStochasticity/Deductions/Results/Exits.lean) |
| Lemma 9.3 | Cubes at a diffusive scale | [`diffusiveScales`](../SpontaneousStochasticity/Deductions/Results/Thresholds.lean) |
| Lemma 9.4 | Exits and dilation in the limit | [`thresholds`](../SpontaneousStochasticity/Deductions/Results/Thresholds.lean) |
| Lemma 9.5 | One step at a prescribed time | [`prescribedCrossing`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Lemma 9.6 | A chain of comparison events | [`comparisonChain`](../SpontaneousStochasticity/Deductions/Results/Exact/Comparison.lean) |
| Lemma 9.7 | The velocity of one shell | [`shellVelocity`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |
| Lemma 9.8 | Response to the change of sign of one shell | [`flipResponse`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) |

## Section 10

| Result | Title | Lean |
|---|---|---|
| Lemma 10.1 | Cell estimate | [`cells`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 10.2 | Moments of $\mathbf s_*^{-1}$ | [`Cellprob.cellCost_moments`](../SpontaneousStochasticity/Cellprob/CostMoment.lean) |
| Lemma 10.3 | The killed semigroup | [`killedSemigroup`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 10.4 | Loads and residuals | [`loadsResiduals`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Proposition 10.5 | The relaxed energy | [`relaxedEnergy`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 10.6 | Graph of the killed generator | [`graphOnPaths`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 10.7 | Sobolev bounds uniform in the viscosity | [`uniformSobolev`](../SpontaneousStochasticity/Deductions/Results/Current.lean) |
| Lemma 10.8 | Commutators at the critical exponent | [`commutator`](../SpontaneousStochasticity/Deductions/Results/Commutator.lean) |
| Lemma 10.9 | The current and the local dissipation | [`localDissipation`](../SpontaneousStochasticity/Deductions/Results/Domain.lean) |

## Section 11

| Result | Title | Lean |
|---|---|---|
| Proposition 11.1 | Stationary dissipation | [`resolventDissipation`](../SpontaneousStochasticity/Deductions/Results/Variance.lean) |
| Proposition 11.2 | Dilated data | [`dissDilation`](../SpontaneousStochasticity/Deductions/Results/Autocorrelation.lean) |

## Section 12

| Result | Title | Lean |
|---|---|---|
| Lemma 12.1 | Two-point balance | [`twoPointBalanceTranslated`](../SpontaneousStochasticity/Deductions/Results/Yaglom.lean) |
| Theorem 12.2 | Yaglom's law | [`Yaglom.yaglomGlobal`](../SpontaneousStochasticity/Statements/Yaglom/YaglomGlobal.lean) |
| Theorem 12.3 | Local form at zero viscosity | [`Yaglom.yaglomLocal`](../SpontaneousStochasticity/Statements/Yaglom/YaglomLocal.lean) |
| Proposition 12.5 | Total mass of the local dissipation | [`Yaglom.yaglomMass`](../SpontaneousStochasticity/Statements/Yaglom/YaglomMass.lean) |
| Lemma 12.6 | Angular flux | [`angularFlux`](../SpontaneousStochasticity/Deductions/Results/Yaglom.lean) |

## Appendix A

| Result | Title | Lean |
|---|---|---|
| Lemma A.1 | Gaussian shells | [`Gaussian.existsUnique_gaussianZeroShellLaw`](../SpontaneousStochasticity/Statements/Gaussian/ExistsUniqueGaussianZeroShellLaw.lean), [`Gaussian.isGaussianZeroShellLaw_gaussianZeroShellLaw`](../SpontaneousStochasticity/Statements/Gaussian/IsGaussianZeroShellLawGaussianZeroShellLaw.lean), [`Gaussian.shellLaw_gaussianShellLaw`](../SpontaneousStochasticity/Statements/Gaussian/ShellLawGaussianShellLaw.lean) |
| Lemma A.2 | Uniqueness of Laplace transforms | [`Classical.laplace_transform_uniqueness`](../SpontaneousStochasticity/Classical/Laplace.lean) |
