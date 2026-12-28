# Contributing

This repository contains the paper *Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows* of S. Armstrong, A. Bou-Rabee and T. Kuusi ([doc/paper.pdf](doc/paper.pdf)), a guide to it, and a formalization of its main theorems in Lean 4.

## Building

```sh
lake exe cache get
lake build
```

Keep the committed `lake-manifest.json`, which fixes the dependencies at exact commits. Please do not run `lake update`.

## Conventions

- A main theorem is in its own file in `SpontaneousStochasticity/Statements`, and the definitions of the statements are in `SpontaneousStochasticity/Statements/Defs`. The file `SpontaneousStochasticity/Proofs/X.lean` contains the last step of the proof of the theorem in `SpontaneousStochasticity/Statements/X.lean`.
- The library contains no `sorry`, `admit` or additional axiom, and no option which raises the limits of Lean. The only `sorry`s are the proofs in the two files `Comparator/Main/Challenge.lean` and `Comparator/Model/Challenge.lean`.
- Apart from the warnings about these `sorry`s, the build has no warnings.
- A change to a statement, or to a definition which it uses, needs a comparison with the paper, the same change in the Challenge file, and an update of [`doc/theorems.md`](doc/theorems.md).

## Checking a change

```sh
lake build
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh Main
scripts/verify-comparator.sh Model
```
