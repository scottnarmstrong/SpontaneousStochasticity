# Step 4. Selection

**In the argument** this step proves Theorem 1.1: for almost every flow the laws of the paths converge as $\nu\to0$, to a process which is still random.

## What is hard

From Step 3 we know the limit of certain expectations: those of $\int e^{-\lambda t}f(X_t) dt$ until the exit from a cube. We want the law of the whole path. At $\nu\gt0$ the process is determined by its generator. At $\nu=0$ the generator is formally $\nabla\cdot\mathbf k\nabla$, and we cannot use it. No smooth function except zero is in its domain (Theorem 1.8), so one cannot test it with smooth functions.

## What the paper does

**The paths do not jump and do not escape.** If the particle is in a cube of the size $3^m$, the time which it needs to leave the cube is of the order of $3^{2m}/\bar s_m$. For most flows the probability that it leaves much earlier is very small. At first this is known for one $\nu$ at a time. But the mean of $e^{-\lambda\tau}$, where $\tau$ is the exit time, converges as $\nu\to0$ by Step 3, and so the bound holds for all small $\nu$ at once. One applies this to a grid of small cubes, which bounds the oscillation of the paths, and to large cubes, which keep the paths in a bounded set. So the laws are tight: every sequence $\nu_n\to0$ has a subsequence along which they converge.

**The limit is determined by its exits from cubes.** Let $\tau$ be the time at which the process leaves the cube $Q$, and let $u$ be the solution in $Q$ from Step 3. For $\nu\gt0$ the Markov property says that

$$e^{-\lambda(t\wedge\tau)} u(X_{t\wedge\tau})+\int_0^{t\wedge\tau}e^{-\lambda s}f(X_s) ds$$

is a martingale: it is the best prediction, at the time $t$, of the integral up to the exit. As $\nu\to0$ the function $u$ converges uniformly. So the same process is a martingale under every limit of the laws, with the limit of $u$. One detail needs care. The exit time is not a continuous function of the path, since a path may touch the boundary and return. So one first stops at the exit from a slightly smaller cube. For almost all sizes of the smaller cube, the paths for which the exit time is not continuous have probability zero. Then the smaller cubes increase to $Q$.

**There is only one such process.** Suppose that under some law all these processes are martingales, for all cubes, all $\lambda\gt0$ and all smooth $f$. Then we know, for given past, the Laplace transform in time of the law of $X_t$ before the exit. A Laplace transform determines the function. So the law at one future time is determined, and step by step the law at finitely many times. Therefore all limits are equal, and the whole family converges. The same lemma is used at $\nu\gt0$, where it shows that the process of Step 1 is well defined. It also gives a part of Theorem 1.7: the limit process is the only solution of this martingale problem.

**The limit is random.** The reason is that the particle does not hit a given point $y$ at a positive time. The paths are Hölder continuous with every exponent $\alpha\lt\frac1{2-\gamma}$, and we may take $\alpha\gt\frac1d$. Look at a path at the times $h,2h,3h,\dots$ up to $T$. If it visits $y$, then at one of these times it is in a ball around $y$ with a radius of the order $h^\alpha$. The flow preserves volumes. So the starting points from which the particle is in this ball at a given time have a total volume, weighted with the probabilities, of the order $h^{\alpha d}$. There are $T/h$ times, and the sum is of the order $h^{\alpha d-1}$, which tends to zero. This shows that the particle does not visit $y$, for almost every starting point. A compactness argument, which uses the estimates of Step 3, extends this to every starting point.

So at every positive time the law of the position has no atoms. No single path has positive probability, and two independent particles from the same point have different paths, almost surely.

## Where to read more

- Paper: Sections 7 and 8.
- Lean: [`quenchedPathSelection`](../SpontaneousStochasticity/Statements/QuenchedPathSelection.lean).

---

[← Step 3: The rate on cubes](3-rate.md) · [The guide](../README.md) · [Step 5: The law at a fixed time →](5-fixed-time.md)
