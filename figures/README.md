# The figures

The simulations are in two dimensions. There the stream matrix is given by one function, the sum of independent shells. The shell $n$ is a Gaussian random field of the size $3^{\gamma n}$. It is made on a periodic grid from white noise, by convolution with a kernel of the radius $0.7\cdot3^n$, and interpolated by cubic splines. The simulation uses eight shells and $\gamma=\frac12$. This is larger than what the theorems allow, since they need a small $\gamma$. With finitely many shells the velocity is smooth at very small scales, so for much smaller viscosities the cloud would become narrow again. The theorems are about infinitely many shells. For a small $\gamma$ the picture would need many more shells: the ratio of the sizes of two shells is $3^\gamma$.

| Figure | What it shows | Program |
|---|---|---|
| [`clouds.gif`](clouds.gif), [`clouds.png`](clouds.png) | 4000 particles which start at the marked point, at the viscosities 30, 3 and 0.3. Top: only the largest shell. Bottom: all eight shells, in the same flow for the three viscosities. The side of a panel is $8.4R_0(T)$, where $T=10^5$ is the final time. | `clouds_data.py`, `clouds.py` |
| [`spread.svg`](spread.svg) | the width of the cloud at the time $T$, divided by the prediction $R_0(T)$ for the full flow at $\nu=0$, on average over eight flows with 400 particles in each | `clouds_data.py`, `clouds.py` |
| [`shells.png`](shells.png) | three shells and the sum of seven shells, with $\gamma=0.1$ and a Gaussian profile | `shell_pictures.py` |
| [`mechanism.svg`](mechanism.svg) | the recursion $s\mapsto s+A_m/s$ with $A_m=3^{2\gamma m}\log3$ and $\gamma=0.1$ for five viscosities, and its derivative | `mechanism.py` |
| [`proof-map.svg`](proof-map.svg), [`whitney.svg`](whitney.svg), [`chain.svg`](chain.svg) | diagrams; the path in the last one is a drawing and not a simulation | `proof_map.py`, `cubes.py` |

The programs are in [`src`](src). The particles are moved in [`shells.c`](src/shells.c), which needs a C compiler with OpenMP. The velocity at a particle is the sum of the velocities of the shells, computed from cubic splines.

To make everything again, install `numpy`, `matplotlib` and `pillow`, and run in the directory `src`:

```sh
mkdir -p data
python clouds_data.py clouds data/clouds.npz
python clouds_data.py spread data/spread.npz
for figure in clouds shell_pictures mechanism proof_map cubes; do python $figure.py; done
```
