# Step 1. The model and the effective diffusivity

**In the argument** this step defines the flow and the particle, and attaches one number to each scale: the effective diffusivity. The rest of the proof is about how these numbers depend on the viscosity $\nu$.

## What is hard

The stream matrix is the sum of the shells $\mathbf j_n$ over all integers $n$. The shell $n$ varies over the distance $3^n$ and has the size $3^{\gamma n}$.

- The small shells, with $n\to-\infty$, are small. Their sum converges, but their derivatives are large, so the sum is not differentiable. The velocity is only a distribution, and the equation $dX_t=\mathbf f(X_t) dt+\sqrt{2\nu} dW_t$ cannot be read literally.
- The large shells, with $n\to+\infty$, are large. Their sum does not converge.

## What the paper does

**Only differences matter.** A large shell is nearly constant near the origin. If a constant antisymmetric matrix is added to the stream matrix, the velocity does not change. So one may subtract from every large shell its value at the origin. Then the sum converges, and it defines the stream matrix $\mathbf k$ up to a constant which has no effect.

**The equation in divergence form.** The particle is the diffusion process with the generator $\nabla\cdot(\nu\mathrm{Id}+\mathbf k)\nabla$. Here no derivative of $\mathbf k$ appears. For $\nu\gt0$ this is an elliptic equation with continuous coefficients. It has a classical theory, and it defines the process.

**The effective diffusivity.** Keep only the shells up to the scale $3^m$. The truncated flow $\mathbf k_m$ is stationary and has a finite range of dependence. Seen from a large distance, the particle in this flow behaves like a Brownian motion with a diffusivity $\bar s_m(\nu)$. By the symmetries of the model it is a number and not a matrix. It has a formula: if $u$ is the solution of

$$-\nabla\cdot(\nu\mathrm{Id}+\mathbf k_m)\nabla u=0$$

whose gradient is stationary and has the mean $e$, a unit vector, then $\bar s_m(\nu)=\nu \mathbb E[\vert\nabla u\vert^2]$.

**What is known at a fixed viscosity.** By [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142),

$$\bar s_m(\nu)\approx\Big(\nu^2+\frac{c_\ast}\gamma 3^{2\gamma m}\Big)^{1/2} ,$$

up to a relative error of the size $\gamma^{1/2}\vert\log\gamma\vert$. The same paper compares the solutions in a cube of the size $3^m$ with those of the equation $-\bar s_m\Delta\bar u=g$, and it bounds their Hölder norms, uniformly in $\nu$. This comparison is made in every cube with the coarse-grained coefficients of the equation. These are matrices which describe the response of a cube to affine boundary data and to a constant force.

As $\nu\to0$ the formula has the limit $\sqrt{c_\ast/\gamma} 3^{\gamma m}$. But this does not show that $\bar s_m(\nu)$ converges: the error does not decrease with $\nu$. So we need another way to compare two viscosities.

![Shells of the stream and their sum](../figures/shells.png)

**Figure.** Three shells and the sum of all shells, in two dimensions.

## Where to read more

- Paper: Section 1.2 for the assumptions, Section 3 for the model and the estimates at a fixed viscosity, Section 4 for the stationary gradients. Appendix A contains an example, built from Gaussian white noise.
- Lean: [`Statements/Defs`](../SpontaneousStochasticity/Statements/Defs) for the definitions, [`Statements/Gaussian`](../SpontaneousStochasticity/Statements/Gaussian) for the example. The estimates at a fixed viscosity are proved in the library [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion) or here.

---

[The guide](../README.md) · [Step 2: The contraction →](2-contraction.md)
