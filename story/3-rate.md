# Step 3. The rate on cubes

**In the argument** this step passes from the effective diffusivities, which are numbers, to the solutions of the equation in a cube, and so to the particle.

## What is hard

Let $Q$ be a cube and $f$ a bounded function. Follow the particle until it leaves $Q$, and take the mean of the integral of $e^{-\lambda t}f(X_t)$ up to this time. As a function of the starting point it is the solution of

$$\lambda u-\nabla\cdot(\nu\mathrm{Id}+\mathbf k)\nabla u=f\quad\text{in }Q,\qquad u=0\ \text{ on }\partial Q .$$

We want to show that $u=u_\nu$ converges as $\nu\to0$, with a rate which is the same for all $f$ with $\vert f\vert\leq1$. The derivative of $\int u_\nu g$ in $\nu$ is again a product of two gradients,

$$-\int_Q\nabla u_\nu\cdot\nabla u^\ast_\nu ,$$

where $u^\ast_\nu$ is the solution for the reversed flow and the datum $g$. In Step 2 such products were bounded for solutions of the equation without a boundary. Here the solutions vanish on the boundary of the cube. Near it they are less regular, and nothing like stationarity is left.

## What the paper does

**Cubes whose size is the distance to the boundary.** Divide $Q$ into smaller cubes. Each of them has a size $r$ which is proportional to its distance to the boundary.

![Cubes near the boundary](../figures/whitney.svg)

On one of these cubes the boundary is not visible. There the pair $u_\nu$, $u^\ast_\nu$ is one of the pairs over which the supremum in the local pairing $\varrho$ is taken. The shells which are larger than the cube do not change this: their constant part has no effect, and the rest is small. So the product on a cube of the size $r$ is at most the local pairing at this scale, times the norms of the two solutions on this cube.

**The sum converges.** The norms are bounded by a small negative power of $r$, by the Hölder estimate up to the boundary. The cubes of the size $r$ fill a layer whose relative volume is $r$. So the sum over all sizes converges, and the rate of Step 2 survives with the same exponent.

**The supremum inside the expectation.** The local pairing is a supremum over all solutions, and its definition takes the mean over the flow *after* the supremum. For this reason the estimate holds, in one flow, for all data $f$ and $g$ and all small viscosities at the same time:

$$\mathbb E\Big[\sup_{0\lt\mu,\mu'\leq\nu} \sup_{\vert f\vert,\vert g\vert\leq1}\Big\vert\int_Q(u_\mu-u_{\mu'}) g\Big\vert\Big]\leq C\nu^{\kappa} .$$

**From averages to points.** The particle starts at a point, so we need convergence at every point, and for all $\nu$ in one fixed flow. The solutions are Hölder continuous, so they are close to their averages over small cubes. The Hölder constant is random and is controlled only for one $\nu$ at a time. But the solution changes little in $L^2$ if $\log\nu$ changes little. So an average of the Hölder constants over a short interval of $\log\nu$ is enough. This gives a rate in the maximum norm for almost every flow.

## Where to read more

- Paper: Section 6 for the rate, Section 7.1 for the convergence at every point.
- Lean: [`Results/Rates.lean`](../SpontaneousStochasticity/Deductions/Results/Rates.lean) for the rate which is uniform in the data (`uniformRate`), and [`UniformRates/Main.lean`](../SpontaneousStochasticity/UniformRates/Main.lean) for the rate in the maximum norm (`closedCubeRate`).

---

[← Step 2: The contraction](2-contraction.md) · [The guide](../README.md) · [Step 4: Selection →](4-selection.md)
