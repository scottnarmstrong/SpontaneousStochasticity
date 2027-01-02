# Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows

[![Build](https://github.com/scottnarmstrong/SpontaneousStochasticity/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/SpontaneousStochasticity/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/SpontaneousStochasticity/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/SpontaneousStochasticity/actions/workflows/comparator.yml)

**Authors: Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi**

This repository contains the paper [*Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows*](doc/paper.pdf) with its [LaTeX source](doc/paper-source), a guide to its proof, and a formalization of its main theorems in Lean 4.

![Particles released from one point in a smooth flow and in a rough flow](figures/clouds.gif)

**Figure.** In each panel, 4000 particles start from the same point. They move in the same flow, which does not change in time, and each of them has its own molecular noise. From left to right the noise becomes weaker. Top: in a smooth flow the particles stay together when the noise is weak. Bottom: in a flow with eight rough shells they separate, for all the noises shown. ([How the pictures are made](figures/README.md))

## The question

A particle is carried by the velocity $\mathbf f$ of a fluid and is hit by the molecules around it. Formally, its position $X_t$ solves

$$dX_t=\mathbf f(X_t) dt+\sqrt{2\nu} dW_t ,$$

where $W_t$ is a Brownian motion and $\nu\gt0$ is the molecular diffusivity, or viscosity. Release two particles from the same point, in the same flow, with independent noises. Then let $\nu$ tend to zero.

If the velocity is Lipschitz continuous, the two paths converge to the same curve, the solution of $\dot x=\mathbf f(x)$. The velocity of a turbulent fluid is rougher than this, and then the equation $\dot x=\mathbf f(x)$ may have many solutions, or no meaning at all. Two questions arise.

1. Do the laws of the paths converge as $\nu\to0$, in one fixed flow?
2. If they do, is the limit still random? Do the two particles separate even though the noise has disappeared?

Randomness which survives the removal of the noise is called **spontaneous stochasticity**. It was found by [Bernard, Gawędzki and Kupiainen 1998](https://doi.org/10.1023/A:1023212600779) in the model of Kraichnan, where the velocity is white in time. Here the velocity does not depend on time. It is chosen once, at random, and then it is fixed.

There is a second side to this. Let $\theta^\nu$ be the concentration of a dye in the same flow, with the diffusivity $\nu$. Its variance decreases only through the molecular diffusion, at the rate $2\nu\Vert\nabla\theta^\nu\Vert_{L^2}^2$. If the loss does not disappear as $\nu\to0$, one speaks of **anomalous dissipation**. The concentration at a point is an average over the paths which arrive there. So a loss which remains in the limit means that these paths remain random.

## The flow

The velocity is the divergence of an antisymmetric matrix $\mathbf k$, the stream matrix, so it is divergence free. The stream matrix is a sum of independent random fields, one for each length $3^n$:

$$\mathbf f=\nabla\cdot\mathbf k,\qquad \mathbf k(x)=\sum_{n\leq0}\mathbf j_n(x)+\sum_{n\geq1}\big(\mathbf j_n(x)-\mathbf j_n(0)\big),\qquad \mathbf j_n(x)\ \text{ has the law of }\ 3^{\gamma n}\mathbf j_0(3^{-n}x) .$$

We call $\mathbf j_n$ a shell. It varies over the distance $3^n$ and has the size $3^{\gamma n}$, where $\gamma\gt0$ is a small number. The matrices $\mathbf j_n(0)$ are subtracted because the sum over the large shells would not converge without this. They are constant, so they do not change the velocity. The flow looks the same at all scales, after a change of units. It is very rough: the stream matrix is Hölder continuous with every exponent below $\gamma$, and its derivative, the velocity, is not a function but a distribution. The dimension is any $d\geq2$. Each shell is stationary, has a finite range of dependence and light tails, and its law has the symmetries of the lattice. The precise assumptions (J0) to (J4) are in Section 1.2 of the paper, which also gives an example.

![Shells of the stream and their sum](figures/shells.png)

**Figure.** In two dimensions the stream matrix is given by one function, and in a smooth flow without noise the particles follow its level lines. Left: three shells. Right: the sum of many shells.

In an [earlier paper](https://arxiv.org/abs/2601.22142) we proved that the particle is superdiffusive, uniformly in $\nu$. In a typical flow the variance of $X_t$, over the molecular noise alone, is close to $2dR_0(t)^2$ when $\nu$ is small, where

$$R_0(t)=\Big(\sqrt{c_\ast/\gamma} t\Big)^{\frac1{2-\gamma}} .$$

The constant $c_\ast$ measures the strength of the shells. Since $\frac1{2-\gamma}\gt\frac12$, the particle spreads faster than a Brownian motion. This says how far the particle goes at each $\nu$. It does not compare two values of $\nu$, and so it does not give a limit.

## The theorems

All theorems hold under the assumptions (J0) to (J4) and for $\gamma\leq\gamma_0$, a small constant which depends on $d$ and $c_\ast$. "Almost every flow" refers to the random choice of the shells.

> **Theorem 1.1 (selection).** For almost every flow the laws of the paths converge as $\nu\to0$, locally uniformly in the starting point. The limits form a Markov process with continuous paths. It is still random: no single path has positive probability, and two independent particles released from the same point have different paths, almost surely.

So the answer to both questions is yes. The noise disappears, but it leaves one definite random process behind, and this process is determined by the flow.

> **Theorem 1.2 (spreading).** Let $D_t$ be the distance of the law of $X_t/R_0(t)$ to the nearest Gaussian law, for the limit process in a fixed flow, started at the origin. The distance is the bounded Lipschitz distance. Then, for every $t\gt0$, on average over the flows,
>
> $$c \gamma^{1/2}\leq\mathbb E[D_t]\leq C\gamma^{1/2}(1+\vert\log\gamma\vert)^{9/2} .$$
>
> With a probability at least $1-\exp(-\gamma^{-1/2}(1+\vert\log\gamma\vert)^{-8})$ over the flows, the law is within $C\gamma^{1/4}$ of the Gaussian law with the covariance $2\mathrm{Id}$, and two independent particles from the same point are at a distance of at least $c_0R_0(t)$ with probability at least $\frac34$.

So the limit is nearly Gaussian, but not Gaussian. The size of the difference is $\gamma^{1/2}$, up to logarithms.

![The width of the cloud as the viscosity decreases](figures/spread.svg)

**Figure.** The width of the cloud of particles in the simulation, as the viscosity decreases. Thin lines: eight different flows. Here $\gamma=\frac12$, which is larger than the theorems allow. In the smooth flow it goes to zero. In the flow with eight rough shells it stays near the prediction for the full flow at $\nu=0$.

> **Theorem 1.3 (tails).** Let $q=\frac{2-\gamma}{1-\gamma}$. Averaged over the flows, the probability that the limit process, started at the origin, has moved by more than $r R_0(t)$ in a given direction is between $e^{-Cr^q}$ and $Ce^{-cr^q}$, for $r\geq1$. Almost surely, the upper bound also holds in the fixed flow, for large $r$.

Since $q\gt2$, the tails are thinner than those of a Gaussian. In almost every flow the law of $X_t$ is not Gaussian, for every starting point and every positive time.

> **Theorem 1.4 (anomalous dissipation).** For almost every flow, every initial concentration $\theta_0\neq0$ in $L^2$ and every time $T\gt0$,
>
> $$\lim_{\nu\to0}2\nu\int_0^T\Vert\nabla\theta^\nu(t)\Vert_{L^2}^2 dt=\int_{\mathbb R^d}\mathrm{var}_x\big[\theta_0(X_T)\big] dx\gt0 ,$$
>
> where $\mathrm{var}_x$ is the variance for the limit process of the reversed flow, started at $x$.

This is the exact form of the connection between the two sides: the variance lost by the dye is the variance created by the random paths.

> **Theorem 1.5 (Yaglom's law).** For almost every flow, consider the stationary concentration with a source in $L^2$ which is not zero and a positive damping. Its flux $\mathsf Y^\nu(r)$ through the scale $r$ satisfies
>
> $$\lim_{r\to0} \lim_{\nu\to0}\frac{\mathsf Y^\nu(r)}r=-\frac4d \lim_{\nu\to0}\nu\Vert\nabla\theta^\nu\Vert_{L^2}^2 ,$$
>
> and the dissipation, which is the limit on the right, is positive.

This is the law of Yaglom (1949), the counterpart for a dye of Kolmogorov's four-fifths law. The flux is the average of the velocity increment times the squared increment of the concentration.

There are three more theorems.

- **Theorem 1.6.** The effective diffusivity at each scale converges as $\nu\to0$, and the difference is at most a power of $\nu$. The estimate behind it is the starting point of the other proofs.
- **Theorem 1.7** describes the limit process through the flow alone, without the approximation by $\nu\gt0$. The usual quadratic form of the generator does not see an antisymmetric matrix. The theorem uses pairs instead, a potential and its current.
- **Theorem 1.8** says how rough the functions in the domain of its generator are. Locally they have $s$ derivatives in $L^2$ for every $s\lt1-\frac\gamma2$. A function which has $1-\frac\gamma2$ of them on a connected open set is constant there. In particular, no smooth function except zero belongs to the domain.

The precise statements, as they are proved in Lean, are in [Theorems](doc/theorems.md).

## The idea

**Compare two viscosities.** Somebody who sees the flow only at the scale $3^m$ and above cannot distinguish the smaller shells from additional diffusion. So there is an effective diffusivity $\bar s_m(\nu)$ at each scale. If one more shell is added to a medium with the diffusivity $s$, the diffusivity increases, and it increases more when $s$ is small. In a simplified picture,

$$s\ \longmapsto\ F(s)=s+\frac{A}{s} ,$$

where $A$ is the strength of the new shell. The shell is weak, so $A/s^2$ is small. The derivative of this map is $1-A/s^2$, which is less than one. Two different viscosities give two different sequences of effective diffusivities. At every shell their difference is multiplied by a number less than one.

![Effective diffusivities for several viscosities](figures/mechanism.svg)

**Figure.** The recursion $s\mapsto F(s)$ for five viscosities, with $\gamma=0.1$. Left: the effective diffusivities along the scales. Right: the sensitivity, which is the logarithmic derivative in $\nu$. The memory of the viscosity fades at an algebraic rate.

**The difficulty.** The picture treats all smaller shells as a medium with a constant diffusivity. This is true only up to an error, and by the best available estimates this error is larger than the gain. The gain at one shell is of the size $\gamma$. After $\gamma^{-1/2}$ shells it is $\gamma^{1/2}$. The error of the approximation is $\gamma^{1/2}$ times a power of $\vert\log\gamma\vert$, so it wins, by a logarithm.

**The way out.** The paper does not compare the diffusivities. It first differentiates in $\nu$, and it follows two quantities at once.

- The *sensitivity* $\vartheta_m=\vert\partial\log\bar s_m/\partial\log\nu\vert$. It is a number between zero and one. It has an exact formula, as the average of the product of two gradients: one of a solution for the flow, one for the reversed flow.
- The *local pairing* $\varrho_m$. It is the largest value which this product can have for solutions in a cube of the size $3^m$.

The error in the equation for $\vartheta$ is not merely small. It is small *and* proportional to $\varrho$. And $\varrho$ itself is controlled by $\vartheta$, up to a part which decreases by the factor $\frac14$ over $\gamma^{-1/2}$ shells. Together,

$$\vartheta_{m+h}+\omega\varrho_{m+h}\leq\big(1-c\gamma^{1/2}\big)\big(\vartheta_m+\omega\varrho_m\big),\qquad h\approx\gamma^{-1/2},\quad\omega\approx\gamma^{1/2} .$$

This is the heart of the paper. Iterated over the scales, it gives a power of $\nu$.

**From numbers to paths.** The same estimate, used on cubes of all sizes near the boundary, gives a rate for the solutions of the equation in a cube. So the exit times and exit positions of the particle converge. The limits on all cubes together determine one process.

![Map of the proof](figures/proof-map.svg)

## The proof, step by step

Each page explains one main step: what is hard, what the paper does, and where to read more.

| Step | Difficulty | Idea |
|---|---|---|
| [1. The model and the effective diffusivity](story/1-model.md) | the sum of the shells diverges | only differences matter |
| [2. The contraction](story/2-contraction.md) | the error is larger than the gain | differentiate first, then follow two quantities |
| [3. The rate on cubes](story/3-rate.md) | one estimate for all data at once | smaller cubes near the boundary |
| [4. Selection](story/4-selection.md) | the limit equation has no direct meaning | a process is determined by its exits from cubes |
| [5. The law at a fixed time](story/5-fixed-time.md) | show that a law is not Gaussian | flip the sign of one shell |
| [6. Dissipation and Yaglom's law](story/6-dissipation.md) | the limit has no gradient | the variance of the paths is the loss |
| [7. Potentials, currents and the generator](story/7-currents.md) | the quadratic form vanishes | keep the current as a second unknown |

## What was known

**The Kraichnan model.** In this model the velocity is Gaussian and white in time. Spontaneous stochasticity was studied there by [Bernard, Gawędzki and Kupiainen 1998](https://doi.org/10.1023/A:1023212600779), by [E and Vanden-Eijnden 2000](https://doi.org/10.1073/pnas.97.15.8200) and by [Le Jan and Raimond 2002](https://doi.org/10.1214/aop/1023481009); see the review of [Falkovich, Gawędzki and Vergassola 2001](https://doi.org/10.1103/RevModPhys.73.913). Since the velocity has no memory, the equations for the averages close. In a flow which does not depend on time there are no such equations.

**Dissipation and random paths.** [Drivas and Eyink 2017](https://doi.org/10.1017/jfm.2017.567) proved the relation between the lost variance and the variance of the paths for smooth flows at positive viscosity. Theorem 1.4 is this relation at $\nu=0$.

**Constructed flows.** There are velocity fields, built for this purpose, with anomalous dissipation: for example by [Drivas, Elgindi, Iyer and Jeong 2022](https://doi.org/10.1007/s00205-021-01736-2), [Colombo, Crippa and Sorella 2023](https://doi.org/10.1007/s40818-023-00162-9), [Armstrong and Vicol 2025](https://doi.org/10.1007/s40818-024-00189-6) and [Hess-Childs and Rowan 2025](https://arxiv.org/abs/2508.00115). Some of these examples also show that the limit $\nu\to0$ need not be unique. In the random flow of this paper the limit exists and is unique, for almost every flow.

**The model of this paper.** The flow with $\gamma=0$ is critical, and it was studied by [Armstrong, Bou-Rabee and Kuusi](https://doi.org/10.1007/s00222-026-01455-z) ([arXiv](https://arxiv.org/abs/2404.01115)). For it there is a [repository](https://github.com/scottnarmstrong/Superdiffusion) with a guide and a Lean proof. The flow with $\gamma\gt0$ is the subject of [our earlier paper](https://arxiv.org/abs/2601.22142), from which we use the estimates at a fixed viscosity.

More references, with a comparison of the results, are in Section 1.7 of the [paper](doc/paper.pdf).

## The Lean proof

Every numbered result of the paper is proved in Lean 4. It is stated as in the paper, by one theorem or by several. The proofs in Lean follow the proofs of the paper, except in a few places, which are [listed](doc/differences.md). The library has about 260,000 lines in 2,150 files. It uses Mathlib and three public libraries: [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) and [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion). The results of our earlier paper which the proof needs are proved there or here, and they are not assumed. There is no `sorry`, and only the three standard axioms of Lean are used.

The formal statements differ from the paper in one assumption: in (J2) the shells have two continuous derivatives. The [list of differences](doc/differences.md) explains this. It also names the classical facts which are proved here because Lean's libraries do not contain them.

- [Theorems](doc/theorems.md): what exactly is proved, in words.
- [Correspondence](doc/correspondence.md): all numbered results of the paper, and the Lean theorems which state them.
- [Differences from the paper](doc/differences.md): the assumption, and the steps which are proved in another way.
- [Building and checking](doc/building.md): how to check everything yourself, and how the repository is organized.

The statements are written a second time in two files, [`Main`](Comparator/Main/Challenge.lean) and [`Model`](Comparator/Model/Challenge.lean), which use nothing from the library of this repository. A third file, [`Selection`](Comparator/Selection/Challenge.lean), states Theorem 1.1, and the fact that its assumptions are satisfied by an example. It imports only Mathlib, so that all definitions behind the theorem can be read in one file. Lean's [comparator](https://github.com/leanprover/comparator) checks that these are the theorems which the library proves.

## Use of AI

The questions, the model, the high-level idea of the proof and the earlier results on which the paper rests are due to the authors. The proofs were developed with AI agents under the direction of the authors. Several of them, among them the contraction and the lower bound in Theorem 1.2, were found by AI agents which searched for simpler arguments. The text of the paper was written by AI agents, also under the direction of the authors, and every proof was checked by agents other than those which wrote it. The Lean code was written by AI agents, mostly GPT-6.2 Sol, and the formal statements were compared with the paper by other agents. This guide and its figures were made with Claude Opus 5.6.

## Citation and license

Please cite the paper, and this repository with [`CITATION.cff`](CITATION.cff). The code is licensed under the [Apache License 2.0](LICENSE). The paper, with its LaTeX source, is © the authors, who license it under the [Creative Commons Attribution 4.0 International License](doc/LICENSE-paper.txt) (CC BY 4.0). To contribute, see [`CONTRIBUTING.md`](CONTRIBUTING.md).
