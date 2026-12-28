# Differences between the paper and the Lean proof

Every numbered result of the paper is stated in Lean as in the paper, by one theorem or by several, with one difference in an assumption. The proofs in Lean follow the proofs of the paper, except in the places listed below.

## The difference in the assumptions

**Regularity of the shells.** The paper assumes in (J2) that a shell is continuously differentiable and that its gradient is locally Lipschitz. In Lean a shell has two continuous derivatives. The reason is that the estimates at a fixed viscosity, which come from the library [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion), are proved there under this assumption. So the Lean theorems hold for a slightly smaller class of flows. The Gaussian example of the paper belongs to it.

## How the objects are described

- **The process at a positive viscosity.** The paper speaks of *the* diffusion with the generator $\nabla\cdot(\nu\mathrm{Id}+\mathbf k)\nabla$. In Lean, as in Proposition 7.8 of the paper, it is constructed as the limit of diffusions with smooth coefficients. The theorems are stated for any family of laws with the given expectations on cubes, and there is only one.
- **The limit process.** Theorem 1.1 gives the limit. The other theorems about the limit process hold for every family of laws which is the limit in the sense of Theorem 1.1, on a measurable set of samples which has probability one and is invariant under the change of sign of the flow.
- **Scalars.** The theorems on dissipation are stated for the solutions of the equation, in the usual weak sense. Their representation by the paths is part of the theorem.

## Classical facts which are proved in Lean

The paper uses classical facts, often with a reference to a textbook. Lean's libraries do not contain all of them, and the missing ones are proved here. These are the main examples.

| Where | The paper uses | In Lean |
|---|---|---|
| Lemma 3.6 | the estimate of De Giorgi, Nash and Moser up to the boundary | proved for cubes, by truncation, the Sobolev inequality and the decay of the oscillation |
| Lemma 7.7 | the local maximum principle | proved for the functions which occur, by truncation and iteration |
| Proposition 7.8, the smooth diffusions | existence and uniqueness for stochastic differential equations | proved path by path for a bounded smooth drift, by Picard iteration |
| Proposition 7.8, Step 1 | Itô's formula, and the smoothness of the solution inside the cube | the formula for the expectations is proved by adding up small time steps. It is applied to mollifications of the solution, whose errors tend to zero, so the smoothness is not needed |
| Corollary 8.3 | the strong Markov property of a Feller process | proved from the Feller property |
| Lemma 9.5 | the positivity of the heat kernel with zero boundary values | proved by comparison with an explicit function |

The estimates at a fixed viscosity from our earlier paper are proved in [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion) or in this library, and they are not assumed. Fernique's theorem is in Mathlib.

## Steps which are proved in another way

- **Lemma 8.4.** The main theorems are stated in Lean for every limit family, as described above. For such a family the duality between the two signs of the flow and the Markov property are obtained from those at positive viscosity, by passing to the limit. They give the invariance of Lebesgue measure and the semigroup property. The paper reads them off from Proposition 2.7.
- **Proposition 2.8.** In the proof, the tightness is a consequence of the uniform convergence of the laws.
- **Proposition 2.9(ii).** The bound for the mass is proved at positive viscosity and passed to the limit. The paper proves it for the limit.
- **Proposition 7.8, Step 5.** As the discount tends to zero, the solutions are bounded in $L^2$ by the norm of the resolvent without discount. The paper uses the energy estimate and Poincaré's inequality.
- **Lemma 9.3(iii).** The mass of the Gaussian density outside the cube is bounded by the probability that a Brownian motion leaves the cube. The paper uses the tail of the coordinates.
- **Remark on bounded sources, Section 10.** The Hölder bound passes to the limit along a subsequence which converges almost everywhere. The paper uses the theorem of Arzelà and Ascoli.
- **Lemma 10.8.** The sum over the frequency bands is passed to the limit by Fatou's lemma. The paper uses that the commutator is a bounded operator.
- **Lemma 10.9, Step 3.** For the independence of the cutoff Lean mollifies the potential, and the paper the test field.
- **Section 3.4.** The moments of the sum of the large shells, which are used in Section 6, are obtained from Lemma 4.5. The paper takes them directly from the assumptions.

## What is not in Lean

The heuristic explanations in Section 2, the comparison with other work, and the open questions at the end of Section 12 are not formalized. Several facts which the paper proves between its numbered results are in Lean too, for instance the regularity of the paths of the limit process, the logarithmic endpoint and the Feller generator after Theorem 1.8, and the strong convergence of the pairs in Section 10.
