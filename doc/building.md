# Building and checking

## Build

Install [elan](https://github.com/leanprover/elan). Then, in the root of the repository:

```sh
lake exe cache get   # download the compiled Mathlib
lake build           # build the library and the comparator files
```

The build is long. Mathlib comes compiled, but the three other libraries are compiled from their sources, and this library has about 260,000 lines. On a machine with four cores it takes several hours and about 16 GB of memory.

All versions are fixed: Lean `v4.35.0-rc2`, and the commits of [Mathlib](https://github.com/leanprover-community/mathlib4), [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) and [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion) which are given in [`lakefile.lean`](../lakefile.lean). The first of the three contains the theory of coarse-grained coefficients, the second one the construction of Markov processes from resolvents, and the third one the estimates at a fixed viscosity for this model.

Two scripts check the sources and the axioms:

```sh
python3 scripts/check-sources.py   # no sorry, no axiom, no option which bypasses the kernel
python3 scripts/check-axioms.py    # the axioms of all theorems in the table of correspondence
```

## Check the statements independently

The theorems are stated a second time in three files.

| File | Contents |
|---|---|
| [`Comparator/Main/Challenge.lean`](../Comparator/Main/Challenge.lean) | Theorems 1.1 to 1.8, and the existence and uniqueness of the process at a positive viscosity |
| [`Comparator/Model/Challenge.lean`](../Comparator/Model/Challenge.lean) | the facts about the flow and its process, the Gaussian example, and the results of Section 12 |
| [`Comparator/Selection/Challenge.lean`](../Comparator/Selection/Challenge.lean) | Theorem 1.1 with the uniqueness of the process at a positive viscosity, and the existence of a flow which satisfies the assumptions; it imports only Mathlib |

They import nothing from this library. In the first two files, all definitions of this repository which the theorems use are written out, and the others come from Mathlib and the three libraries. The file `Solution.lean` next to each of them imports the theorems from the library.

The third file also contains the definitions which come from the three libraries, so a reader needs to know only Mathlib. Some definitions of the process are written there in a simpler way, and the file `Solution.lean` next to it proves that they agree with those of the library.

The proofs in these three files are the only `sorry` in the repository.

Lean's [comparator](https://github.com/leanprover/comparator) checks that the Challenge and the Solution state the same theorems and that the proofs use only the three standard axioms. It also checks the proofs again with Lean's kernel and with the independent kernels which come with Lean. It needs `bubblewrap`, and the system must allow it to create user namespaces:

```sh
scripts/verify-comparator.sh Main
scripts/verify-comparator.sh Model
scripts/verify-comparator.sh Selection
```

So a reader who wants to be sure what is proved has to read only the Challenge files. The two badges at the top of the [guide](../README.md) show the last results of the build and of the comparator on the main branch. The page behind each badge shows which commit was checked.

## What is where

| Path | Contents |
|---|---|
| [`SpontaneousStochasticity/Statements`](../SpontaneousStochasticity/Statements) | the main theorems, one in each file; the definitions are in `Defs` |
| [`SpontaneousStochasticity/Deductions/Results`](../SpontaneousStochasticity/Deductions/Results) | the numbered results of the paper, each with its proof put together from the other folders |
| [`SpontaneousStochasticity/Deductions`](../SpontaneousStochasticity/Deductions) | the proofs of the single results, one folder for each; the results which a proof uses are its hypotheses there |
| [`SpontaneousStochasticity/BlockExpansion`](../SpontaneousStochasticity/BlockExpansion), [`UniformRates`](../SpontaneousStochasticity/UniformRates) | the contraction (Sections 4 and 5) and the rates (Sections 6 and 7.1) |
| [`SpontaneousStochasticity/PathResults`](../SpontaneousStochasticity/PathResults), [`CurrentResults`](../SpontaneousStochasticity/CurrentResults) | facts about the paths of the process (Sections 7 to 9), and about potentials and currents (Section 10) |
| the other folders of [`SpontaneousStochasticity`](../SpontaneousStochasticity) | the proofs, by subject; [Correspondence](correspondence.md) says where the results of the paper are |
| [`Comparator`](../Comparator) | the independent check of the statements |
| [`scripts`](../scripts) | the checks |
| [`doc`](.) | the paper as [PDF](paper.pdf) and its [LaTeX source](paper-source), and the reference pages |
| [`story`](../story), [`figures`](../figures) | the guide |
