# Step 5. The law at a fixed time

**In the argument** this step proves Theorems 1.2 and 1.3. At a fixed time the law of the particle is close to a Gaussian law, at a distance of the order $\gamma^{1/2}$, up to logarithms. It is not Gaussian, and its tails are thinner.

## The upper bound: close to a Gaussian

**What is hard.** Homogenization compares two equations in a cube which do not depend on time. The law at the time $t$ is about an equation which does. A usual way to pass from one to the other is to approximate the law at the time $t$ by the law at a random time near $t$. This loses a large power of $\gamma$.

**What the paper does.** Let $P_h$ be the evolution of the particle over a time $h$, stopped at the boundary of a cube, and $H_h$ the one of a Brownian motion with the effective diffusivity. Let $\mathsf G$ be the difference of the solution operators of the two *stationary* equations in the cube. There is an identity which expresses $P_hf-H_hf$ through $\mathsf G$, applied to $\Delta f$ and $\Delta^2f$ along the heat flow. The Markov property of the particle is all that is needed for it. So the comparison for the stationary equation gives the comparison at a deterministic time, without a loss, if $f$ has two derivatives.

A test function for the distance of two laws has only one derivative. So the time interval $[0,t]$ is cut into pieces of the lengths $\frac t2,\frac t4,\frac t8,\dots$. On a piece of the length $2^{-j}t$ the function has already been smoothed by the heat flow over the same length of time. The error on this piece is $2^{-j/2}$ times the error of homogenization. The sum over $j$ converges. The pieces go down to the length $\gamma t$, and the last one is too short to matter.

## The lower bound: not a Gaussian

**What is hard.** We know the law only up to an error of the order $\gamma^{1/2}$, up to logarithms, and we want to see a deviation of the order $\gamma^{1/2}$.

**A quantity which vanishes for every Gaussian law.** Let $w(n)$ be the mean of $e^{inZ}$ for a real random variable $Z$. If $Z$ is Gaussian with the mean $a$ and the variance $\sigma^2$, then $w(n)=e^{ina-n^2\sigma^2/2}$, and so

$$w(2) \overline{w(1)}^{ 2}=e^{-3\sigma^2}$$

is a real number, whatever $a$ and $\sigma$ are. So the imaginary part of this expression measures the distance to all Gaussian laws at once.

**Flip one shell.** Take the shell whose scale is the distance which the particle travels in the time $t$, and change its sign. Since the shells are independent and symmetric, the new flow has the same probability as the old one. If the imaginary part changes by an amount $\delta$, then it cannot be small in both flows. So its mean absolute value is at least half the mean of $\vert\delta\vert$.

**The change is visible.** The two flows differ by twice one shell. This difference is known exactly, so the change of the law is known to the first order. It is linear in the velocity of the shell and has the order $\gamma^{1/2}$. The error is of the *second* order, $\gamma$ times a power of $\vert\log\gamma\vert$. This is the point of the argument: the large error of homogenization is nearly the same for both flows, and it cancels in the difference. What remains is to check that the linear term is not zero. It is a Fourier multiplier with a nonnegative symbol, applied to the velocity of the shell, and the assumptions on the shell say that it has a part of its spectrum where the symbol is positive.

## The tails

![A chain of cubes](../figures/chain.svg)

The exponent $q=\frac{2-\gamma}{1-\gamma}$ comes from counting. To travel the distance $rR_0(t)$ in the time $t$, the particle can cross $n$ cubes of the size $rR_0(t)/n$, one after the other, each of them in its natural time. A cube of the size $\ell$ has the natural time $\ell^{2-\gamma}$, up to a constant. The times add up to $t$ if $n=r^q$. Each crossing has a probability which is bounded from below, so the total probability is $e^{-Cr^q}$.

For the upper bound one uses that a faster crossing is unlikely. For the lower bound the flow must be normal in all $n$ cubes. A failure of homogenization in one cube is rare, but the cubes are not independent, because the large shells are common to many of them. The proof follows the cubes one by one. It shows that the first $n$ cubes are all normal with a probability of at least $e^{-n}$, and this is enough.

Since $q\gt2$, the tails are thinner than those of every Gaussian law which is not a point. So in almost every flow the law is not Gaussian, for every starting point and every positive time.

## Where to read more

- Paper: Section 9. The comparison of the two evolutions is Section 9.1, the upper bound Section 9.2, the tails Section 9.3, the flip Section 9.4.
- Lean: [`spreadingAtFixedTime`](../SpontaneousStochasticity/Statements/SpreadingAtFixedTime.lean), [`tailsAtFixedTime`](../SpontaneousStochasticity/Statements/TailsAtFixedTime.lean), and [`Results/FixedTime.lean`](../SpontaneousStochasticity/Deductions/Results/FixedTime.lean) for the comparison with a Gaussian law (`gaussianApproximation`) and for the flip (`flipResponse`, `deviation`).

---

[← Step 4: Selection](4-selection.md) · [The guide](../README.md) · [Step 6: Dissipation and Yaglom's law →](6-dissipation.md)
