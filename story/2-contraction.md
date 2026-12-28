# Step 2. The contraction

**In the argument** this is the central step. It shows that the effective diffusivity at the scale $3^m$ forgets the viscosity: the dependence on $\nu$ decreases like a power of the length $3^m$.

## The picture

Add to a medium with the constant diffusivity $s$ one weak shell. The diffusivity becomes $F(s)=s+A/s$, where $A$ is the strength of the shell. This is the formula of the second order in the shell. It says that a shell helps more if the medium diffuses less.

The derivative is $F'(s)=1-A/s^2$. So two media with different diffusivities become more similar when the same shell is added to both. In the variable $\log s$ the difference is multiplied by

$$\frac{s^2-A}{s^2+A} .$$

In the model $s^2$ is close to $\frac{c_\ast}\gamma3^{2\gamma m}$, and $A$ is $c_\ast\log3\cdot3^{2\gamma m}$. The factor is about $1-2\gamma\log3$ for each shell. After $k$ shells it is about $3^{-2\gamma k}$, which is a power of the ratio of the effective diffusivities.

![Effective diffusivities for several viscosities](../figures/mechanism.svg)

**Figure.** The recursion for five viscosities. In the right picture the slope of the lines is the rate.

## What is hard

The smaller shells are not a medium with a constant diffusivity. Homogenization says that they act like one, up to a relative error of the size $\gamma^{1/2}$ times a power of $\vert\log\gamma\vert$.

Homogenization needs a separation of scales, so one cannot add only one shell. The paper adds a block of $h\approx\gamma^{-1/2}$ shells. The gain of a block is $\gamma h\approx\gamma^{1/2}$. This is smaller than the error, by a power of $\vert\log\gamma\vert$. So a direct comparison of $\bar s_m(\nu)$ and $\bar s_m(\nu')$ fails.

## What the paper does

**Differentiate first.** Let $u$ be the stationary solution for the flow $\mathbf k_m$, and $u^\ast$ the one for the reversed flow $-\mathbf k_m$. There is an exact formula:

$$\partial_\nu\bar s_m(\nu)=\mathbb E\big[\nabla u\cdot\nabla u^\ast\big] ,\qquad \vartheta_m=\Big\vert\frac{\partial\log\bar s_m}{\partial\log\nu}\Big\vert=\frac{\vert\mathbb E[\nabla u\cdot\nabla u^\ast]\vert}{\mathbb E[\vert\nabla u\vert^2]} .$$

By the Cauchy–Schwarz inequality $\vartheta_m\leq1$. If the gradients of the two solutions decorrelate, then $\vartheta_m$ is small. We call it the sensitivity.

**A block of shells.** To the first order, the new shells change $\nabla u$ by a gradient which is linear in them. The new shells are independent of the old ones and have mean zero. The proof fixes the old shells and averages over the new ones.

- The term of first order disappears, because it is odd in the new shells.
- In the term of second order the average produces a constant vector. A constant vector is not a force, since its divergence is zero.

The errors which remain are of the order $\gamma h^{1/2}\approx\gamma^{3/4}$. This is smaller than the gain $\gamma^{1/2}$. No logarithm is lost, since the argument never replaces the old shells by a constant medium. With $\mu\approx\gamma h\log3$ it gives

$$\bar s_{m+h}=(1+\mu)\bar s_m+\dots ,\qquad \partial_\nu\bar s_{m+h}=(1-\mu) \partial_\nu\bar s_m+\dots .$$

**The second quantity.** The error in the second formula must be small compared with $\partial_\nu\bar s_m$ itself, and this number tends to zero. The error is an average of products of the same type, one gradient for the flow and one for the reversed flow, but for other solutions than $u$ and $u^\ast$, and only in cubes of the size $3^m$. So we define the local pairing $\varrho_m$. For each flow, take the largest value of the average of such a product over a cube of this size, for all normalized solutions. Then take the mean over the flow, or more precisely the fourth moment. The error in $\nu \partial_\nu\bar s_{m+h}$ is then at most $C\gamma h^{1/2} \bar s_m \varrho_m$.

**The local pairing also decreases.** Divide a cube of the size $3^{m+h}$ into cubes of the size $3^m$, and collect them in groups. On a group, a solution at the large scale is close to a solution with affine data. For such data the mean of the product is the sensitivity. Its fluctuations average out over the group, because distant cubes are independent. This gives

$$\varrho_{m+h}\leq C\vartheta_m+\tfrac14\varrho_m .$$

**Together.** Take the sum of $\vartheta_m$ and a small multiple of $\varrho_m$. With $\omega\approx\gamma^{1/2}$ the two inequalities combine to

$$\vartheta_{m+h}+\omega\varrho_{m+h}\leq(1-c\gamma^{1/2})(\vartheta_m+\omega\varrho_m) .$$

This holds as soon as the shells dominate the viscosity. The number of blocks between the scale where this begins and the scale $3^m$ is proportional to $\gamma^{-1/2}\log(\bar s_m/\nu)$. So

$$\vartheta_m+\omega\varrho_m\leq C\Big(\frac\nu{\bar s_m}\Big)^{\kappa}$$

with an exponent $\kappa\gt0$ which does not depend on $\gamma$. After an integration in $\nu$ this is Theorem 1.6.

## Where to read more

- Paper: Section 2 for the idea, Section 4 for the estimates at one scale, Section 5 for the proof.
- Lean: [`Results/Block.lean`](../SpontaneousStochasticity/Deductions/Results/Block.lean) has the contraction (`blockContraction`) and its steps: `difference`, `variation`, `secondOrder`, `averagedEquation` and `averagedGradient` for one block of shells, `addingBlock` for the energies and `pairingAcrossBlock` for the pairings. The theorem is [`inviscidEffectiveDiffusivity`](../SpontaneousStochasticity/Statements/InviscidEffectiveDiffusivity.lean).

---

[← Step 1: The model](1-model.md) · [The guide](../README.md) · [Step 3: The rate on cubes →](3-rate.md)
