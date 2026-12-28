# Step 6. Dissipation and Yaglom's law

**In the argument** this step proves Theorems 1.4 and 1.5. The dye loses variance in the limit $\nu\to0$, and the loss determines the flux through the small scales.

## The loss is the variance of the paths

Let $\theta^\nu$ be the concentration, with the initial value $\theta_0$. It is an average over the paths of the reversed flow,

$$\theta^\nu(t,x)=\mathbb E_x\big[\theta_0(X_t)\big] .$$

By the energy identity the dissipation up to the time $T$ is

$$2\nu\int_0^T\Vert\nabla\theta^\nu\Vert_{L^2}^2 dt=\Vert\theta_0\Vert_{L^2}^2-\Vert\theta^\nu(T)\Vert_{L^2}^2 .$$

By Step 4 the paths converge, so $\theta^\nu(T)$ converges to $\theta^\ast(T,x)=\mathbb E_x[\theta_0(X_T)]$, now with the limit process. The flow preserves volumes, so the integral over $x$ of $\mathbb E_x[\theta_0(X_T)^2]$ is $\Vert\theta_0\Vert_{L^2}^2$. Together, the loss is

$$\int_{\mathbb R^d}\Big(\mathbb E_x\big[\theta_0(X_T)^2\big]-\mathbb E_x\big[\theta_0(X_T)\big]^2\Big) dx ,$$

the variance of the initial value along the limiting paths, integrated over the starting points.

## The loss is positive

**What is hard.** The paths are random, but this does not exclude that some special function $\theta_0$ is constant along them.

**What the paper does.** Suppose that there is no loss up to the time $T$, and let $v_\nu$ be the integral of $\theta^\nu$ over a time interval $[0,s]$. It solves the stationary equation with a right side which is bounded in $L^2$, and its energy $\nu\Vert\nabla v_\nu\Vert_{L^2}^2$ tends to zero. For smooth coefficients this would say nothing. Here the many small shells help: a gradient estimate, uniform in $\nu$, bounds the averages of $\nabla v_\nu$ over cubes by the energy and by the right side ([Step 7](7-currents.md)). It follows that the limit of $v_\nu$ is constant, and therefore zero. This holds for every $s$, and so $\theta_0=0$.

There is also a bound which does not depend on the shape of $\theta_0$. Suppose that $\theta_0$ does not depend on the flow and vanishes outside of a ball of the radius $\ell$. Then on average over the flows at least half of $\Vert\theta_0\Vert_{L^2}^2$ is lost at the time when the particles have spread over a multiple of $\ell$. What remains is the mean of $\theta_0(X)\theta_0(Y)$ for two independent particles from the same point, integrated over this point. It vanishes if the particles are farther apart than $2\ell$. By Theorem 1.2 they are, with high probability.

## Yaglom's law

Add a source $f$ and a damping $\lambda$, and look at the stationary concentration:

$$\lambda\theta^\nu+\mathbf f\cdot\nabla\theta^\nu-\nu\Delta\theta^\nu=f .$$

The source supplies variance, and the damping and the molecular diffusion remove it. The molecular part acts at very small scales when $\nu$ is small, so the variance must pass through every larger scale $r$. The flux through the scale $r$ is measured by the increments over the distance $r$: the increment of the velocity in the direction of the separation, times the squared increment of $\theta^\nu$, on average over all positions and directions.

**The balance.** For $\nu\gt0$ there is an exact equation for the product of the concentrations at two points at the distance $r$. Averaged over the directions, it says that the flux divided by $r$ is the sum of a molecular term and a term with the source.

- If $\nu\to0$ first, the molecular term disappears for every fixed $r$.
- Then, as $r\to0$, the term with the source converges to $-\frac4d$ times the difference between what the source supplies and what the damping removes.

This difference is the dissipation. So the flux is $-\frac4d r$ times the dissipation, for small $r$. If the limits are taken in the other order, the result is zero: at a fixed $\nu$ the gradient of the concentration is in $L^2$, and the two terms cancel as $r\to0$. The law also holds along $r_\nu\to0$ if $r_\nu$ is much larger than $\sqrt\nu$.

**The velocity is a distribution.** So the product in the flux has no direct meaning. The paper defines it as a limit over smooth flows, and it proves that the limit exists and does not depend on the approximation. At $\nu=0$ there is also a local version, in a window. There the current of Step 7 replaces the product of the velocity and the concentration.

## Where to read more

- Paper: Section 8.5 for the energy identity, Section 11 for the stationary problem, Section 12 for Yaglom's law.
- Lean: [`anomalousDissipation`](../SpontaneousStochasticity/Statements/AnomalousDissipation.lean) and the folder [`Statements/Yaglom`](../SpontaneousStochasticity/Statements/Yaglom).

---

[← Step 5: The law at a fixed time](5-fixed-time.md) · [The guide](../README.md) · [Step 7: Potentials, currents and the generator →](7-currents.md)
