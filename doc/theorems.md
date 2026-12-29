# The theorems which are proved in Lean

This page says in words what the Lean theorems state. Each of them is in its own file in [`SpontaneousStochasticity/Statements`](../SpontaneousStochasticity/Statements), and the definitions of this library which they use are in the folder [`Defs`](../SpontaneousStochasticity/Statements/Defs) next to them. The conditions on the shells, weak solutions and Markov families are defined in the three other libraries.

## The setting

The dimension is $d\geq2$, and $c_\ast\gt0$. The theorems of the introduction and the two theorems on the local form of Yaglom's law give a number $\gamma_0\in(0,\frac1{32}]$ which depends only on $d$ and $c_\ast$, and they hold for all $0\lt\gamma\leq\gamma_0$. The theorems on the stream, on the process at a positive viscosity and on the balance at two points hold for all $0\lt\gamma\leq\frac1{32}$.

- **The shells.** A sample is a sequence $(\mathbf j_n)$, with $n\in\mathbb Z$, of antisymmetric matrix fields on $\mathbb R^d$. The predicate `ShellLaw d gamma cstar P` says that the probability measure $P$ on such sequences satisfies the assumptions (J0) to (J4) of the paper: independence and self-similarity, stationarity and finite range, regularity with Gaussian tails, symmetry, and nondegeneracy with the constant $c_\ast$. In Lean the shells have two continuous derivatives ([Differences](differences.md)).
- **The stream.** `OmegaReg d gamma` is the set of the samples for which the sums converge well. It has probability one. For a sample in this set, `anchoredStream` is the stream matrix $\mathbf k$, with the additive constant which makes the large shells vanish at the origin.
- **The process at a positive viscosity.** `IsViscousPathFamily` characterizes the laws of the paths for the viscosity $\nu\gt0$. It asks for a strong Markov family with continuous paths which has the right expectations on every cube: if the process starts in the cube $Q$ and is stopped when it leaves $Q$, then the integral of $e^{-\lambda t}f(X_t)$ has as its expectation the solution $u$ of $\lambda u-\nabla\cdot(\nu\mathrm{Id}+\mathbf k)\nabla u=f$ in $Q$ with $u=0$ on the boundary. There is exactly one such family (`existsUniqueViscousPathFamily`).
- **The limit process.** `IsInviscidLimitFamily` says that a family of laws, for all samples in a measurable set which has probability one and is invariant under the change of sign, is the limit of the laws for $\nu\gt0$ as $\nu\to0$, locally uniformly in the starting point, in the distance of Lévy and Prokhorov. Theorem 1.1 says that it exists. The other theorems about the limit process hold for *every* such family. So they do not depend on how the family is constructed.

## The theorems of the introduction

| Paper | Lean | What it says |
|---|---|---|
| Theorem 1.1 | [`quenchedPathSelection`](../SpontaneousStochasticity/Statements/QuenchedPathSelection.lean) | For almost every sample the limit exists. It is jointly measurable, continuous in the starting point, a strong Markov process with the Feller property, no path on a time interval has positive probability, and a given point is almost surely not visited at a positive time. |
| Theorem 1.2 | [`spreadingAtFixedTime`](../SpontaneousStochasticity/Statements/SpreadingAtFixedTime.lean) | The two bounds for the mean distance to the Gaussian laws, and the event of high probability on which the law is close to a Gaussian, has small mass in small balls, and two particles separate. |
| Theorem 1.3 | [`tailsAtFixedTime`](../SpontaneousStochasticity/Statements/TailsAtFixedTime.lean) | The two bounds for the averaged tails with the exponent $q$, and the upper bound in almost every flow. |
| Theorem 1.4 | [`anomalousDissipation`](../SpontaneousStochasticity/Statements/AnomalousDissipation.lean) | The solutions of the equation for the concentration exist, are unique, and are averages over the paths. The dissipation converges to the integral of the variance, which is positive for every datum except zero. For a fixed datum supported in a ball of radius $\ell$, the mean loss up to the time at which the particles have spread over a multiple of $\ell$ is at least half of $\Vert\theta_0\Vert_{L^2}^2$, for $0\lt\nu\leq\ell^\gamma$ and in the limit. All of this holds for both signs of the flow. |
| Theorem 1.5 | [`Yaglom.yaglomGlobal`](../SpontaneousStochasticity/Statements/Yaglom/YaglomGlobal.lean) | Yaglom's law if $\nu\to0$ first, and along $r_\nu\to0$ with $r_\nu/\sqrt\nu\to\infty$, with the formula for the dissipation, which is positive. |
| Theorem 1.6 | [`inviscidEffectiveDiffusivity`](../SpontaneousStochasticity/Statements/InviscidEffectiveDiffusivity.lean) | The effective diffusivities converge at an algebraic rate, with the scaling and the size of the limit. |
| Theorem 1.7 | [`potentialCurrentPathLaw`](../SpontaneousStochasticity/Statements/PotentialCurrentPathLaw.lean) | The currents converge, the potentials are characterized by the equality case, and the limit process is the only solution of the martingale problem. |
| Theorem 1.8 | [`generatorDomainRegularity`](../SpontaneousStochasticity/Statements/GeneratorDomainRegularity.lean) | The functions in the domain of the generator are locally in $H^s$ for all $s\lt1-\frac\gamma2$, and in $H^{1-\gamma/2}$ only where they are constant. |

## The other theorems

| Paper | Lean | What it says |
|---|---|---|
| Section 3.1 | [`omegaReg_properties`](../SpontaneousStochasticity/Statements/OmegaRegProperties.lean) | The set of regular samples has probability one and is invariant under the change of sign, translations and changes of scale. |
| Section 3.1 | [`anchoredStream_tendstoLocallyUniformly`](../SpontaneousStochasticity/Statements/AnchoredStreamConvergence.lean) | The two sums which define the stream converge locally uniformly. |
| Section 7 | [`existsUniqueViscousPathFamily`](../SpontaneousStochasticity/Statements/ExistsUniqueViscousPathFamily.lean), [`viscousPathFamily_properties`](../SpontaneousStochasticity/Statements/ViscousPathFamilyProperties.lean) | The process at a positive viscosity exists, is unique, is measurable in the sample, and has the Feller property. |
| Appendix A | [`Gaussian`](../SpontaneousStochasticity/Statements/Gaussian) (four theorems) | The Gaussian example satisfies the assumptions. In particular the theorems are not empty: for small $c_\ast$ and every $\gamma\leq\frac14$ there is a law of the shells as assumed. |
| Section 12 | [`Yaglom.twoPointBalance`](../SpontaneousStochasticity/Statements/Yaglom/TwoPointBalance.lean) | The balance for the scalar at two points at a positive viscosity, the flux as a limit over smooth streams, and the limit zero if $r\to0$ first. |
| Section 12 | [`Yaglom.yaglomLocal`](../SpontaneousStochasticity/Statements/Yaglom/YaglomLocal.lean), [`Yaglom.yaglomMass`](../SpontaneousStochasticity/Statements/Yaglom/YaglomMass.lean) | Yaglom's law in a window at zero viscosity, and the total mass of the local dissipation. |
| Section 12 | [`Yaglom.isCurrentPair_unique`](../SpontaneousStochasticity/Statements/Yaglom/IsCurrentPairUnique.lean) | The current in the local law does not depend on the choices in its definition. |

The same statements, with every definition of this repository written out, are in [`Comparator/Main/Challenge.lean`](../Comparator/Main/Challenge.lean) and [`Comparator/Model/Challenge.lean`](../Comparator/Model/Challenge.lean). Theorem 1.1 is also stated in [`Comparator/Selection/Challenge.lean`](../Comparator/Selection/Challenge.lean), which imports only Mathlib.
