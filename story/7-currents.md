# Step 7. Potentials, currents and the generator

**In the argument** this step proves Theorems 1.7 and 1.8. It describes the limit process by an equation in the flow itself, without the approximation by $\nu\gt0$.

## What is hard

A diffusion process is often described by its energy. For the generator $\nabla\cdot(\nu\mathrm{Id}+\mathbf k)\nabla$ the energy of a function $u$ is $\nu\int\vert\nabla u\vert^2$. The matrix $\mathbf k$ does not contribute, because $\nabla u\cdot\mathbf k\nabla u=0$ for an antisymmetric matrix. If one puts $\nu=0$ in this formula, nothing is left. The formula does not see the flow at all.

## What the paper does

**Two unknowns.** Keep, besides the potential $u$, its current $j$, which is $(\nu\mathrm{Id}+\mathbf k)\nabla u$ for $\nu\gt0$. For an arbitrary pair consider

$$\nu\int\vert\nabla v\vert^2+\frac1\nu\int\vert j-\mathbf k\nabla v\vert^2 .$$

This is at least $2\Vert\nabla v\Vert_{L^2}\Vert j-\mathbf k\nabla v\Vert_{L^2}$, for every $\nu$. The product does not contain $\nu$. So one can look at sequences of pairs $(v_n,j_n)$ in a cube, where $v_n$ vanishes on the boundary, for which $v_n\to u$, $-\nabla\cdot j_n\to w$ and $j_n-\mathbf k\nabla v_n\to0$ in $L^2$. The gradients $\nabla v_n$ may become large. The smallest possible limit of the products is the relaxed energy $\Phi(u,w)$ of the potential $u$ with the source $w$.

**The equality case.** An integration by parts shows that $\Phi(u,w)\geq\vert\int uw\vert$. The theorem says that the equation $\Phi(u,f-\lambda u)=\int u(f-\lambda u)$ has exactly one solution $u$, for every $\lambda\gt0$ and every smooth $f$ with compact support in the cube. This $u$ is the function of the limit process from [Step 3](3-rate.md). So the limit process can be found from the flow alone: solve the equation for $u$, and then use the martingales of [Step 4](4-selection.md).

**A gradient estimate which is uniform in the viscosity.** The energy bound for $\nabla u$ is of the order $\nu^{-1/2}$. But the shells make the medium diffuse. The averages of $\nabla u$ over cubes of the size $r$ are bounded by the energy, with a factor $r^{-a/2}$ instead of $\nu^{-1/2}$, where $a$ is any number larger than $\gamma$, and by a term with the source. This comes from the coarse-grained coefficients of the cubes, which are bounded from below by a power of $r$. The constants depend on the flow, and they are bounded along a sequence $\nu_i\to0$. The convergence rate of Step 3 fills the gaps between the $\nu_i$. If one sums over all scales, one finds that $u$ has locally $s$ derivatives in $L^2$, for every $s\lt1-\frac\gamma2$, uniformly in $\nu$. The currents converge as well. The limit current is $\mathbf k\nabla u$. This product has a meaning, since the Hölder exponent of $\mathbf k$ is large enough to be paired with the derivatives which $u$ has.

**The threshold is sharp.** Suppose that $u$ is in the domain of the generator and has $1-\frac\gamma2$ derivatives in $L^2$. Then a computation as in the theory of Onsager's conjecture shows that its local dissipation vanishes. Regularize $u$ at the scale $r$ and compute its energy balance. The only term which could survive is a commutator, which contains one increment of $\mathbf k$, of the size $r^\gamma$, and two gradients of $u$, of the size $r^{-\gamma/2}$ each. The powers cancel, and only a logarithm is left. At this critical exponent a finer estimate holds. At the scales $r=2^{-n}$ the terms are summable with the weights $\frac1{n+1}$. The terms also converge, to the local dissipation. The sum of $\frac1{n+1}$ is infinite, so the limit can only be zero. But if the local dissipation vanishes, then $u$ is constant, by the argument of [Step 6](6-dissipation.md).

So a function in the domain of the generator is either constant on a connected open set, or it is rough there. In particular no smooth function except zero belongs to the domain. This is why the process cannot be tested with smooth functions.

## Where to read more

- Paper: Section 10.
- Lean: [`potentialCurrentPathLaw`](../SpontaneousStochasticity/Statements/PotentialCurrentPathLaw.lean) and [`generatorDomainRegularity`](../SpontaneousStochasticity/Statements/GeneratorDomainRegularity.lean).

---

[← Step 6: Dissipation and Yaglom's law](6-dissipation.md) · [The guide](../README.md)
