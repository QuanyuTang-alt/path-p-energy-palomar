# Path-Minimality of p-Energy for Connected Graphs

**Authors: Yinchen Liu, Quanyu Tang.**

[![Lean build and axiom audit](https://github.com/QuanyuTang-alt/path-p-energy-palomar/actions/workflows/lean.yml/badge.svg)](https://github.com/QuanyuTang-alt/path-p-energy-palomar/actions/workflows/lean.yml)
[![Comparator and independent kernel](https://github.com/QuanyuTang-alt/path-p-energy-palomar/actions/workflows/comparator.yml/badge.svg)](https://github.com/QuanyuTang-alt/path-p-energy-palomar/actions/workflows/comparator.yml)

Doubao Work developed this Lean 4 formalization from the authors’ original informal proof in [arXiv:2605.22730v3](https://arxiv.org/abs/2605.22730v3). No independent human review is claimed. The manuscript and its TeX sources are not included.

## What is proved

This repository formalizes [Theorem 1.3](https://arxiv.org/html/2605.22730v3#S1.Thmtheorem3). For a finite simple connected graph with $n$ vertices, its adjacency $p$-energy is the sum of the $p$th powers of the absolute values of the adjacency eigenvalues, counted with multiplicity. For every real $p\ge 2$, the path on $n$ vertices has no greater energy. For each real $p\gt 2$, equality holds if and only if the graph is isomorphic to that path. No uniqueness is asserted at $p=2$.

- [`PathEnergy/MainTheorem.lean`](PathEnergy/MainTheorem.lean) proves `PathEnergy.path_minimality` without any auxiliary mathematical hypotheses. [`PathEnergy/Definitions.lean`](PathEnergy/Definitions.lean) uses mathlib’s real Hermitian eigenspectrum and the graph `SimpleGraph.pathGraph`.
- [`Challenge.lean`](Challenge.lean) states the problem independently, with the energy definitions written out and only mathlib imports. Its one deliberate `sorry` is isolated from the proof. [`Solution.lean`](Solution.lean) exports the same statement as `PathEnergy.theorem_1_3`, using the substantive proof rather than importing the Challenge.
- The Solution uses only `propext`, `Classical.choice`, and `Quot.sound`. The scalar polynomial bounds used in the proof are checked in Lean; no external certificate is trusted as a premise.

## Proof and deviations from the manuscript

The endpoint exponents are handled by adjacency moments. For $2\lt p\lt 4$, the proof uses a connected bipartite cut, integrated resolvent comparison, and a Mellin identity. For $p\gt 4$, it proves the required second-order stop-loss inequality via rank-one deletion, the analysis of even cycles and sparse suns, and a leaf-count induction for tree shifts. Continuity at threshold zero and the fourth moment provide the strict comparison used in the equality case.

No change to the hypotheses or conclusion is known. The tree-shift proof replaces differentiation along individual eigenvalue branches by differentiation of a spectral sum along a fixed positive semidefinite matrix family. The local deletion cases use direct bounds; the full sharp path splicing theorem (Theorem 4.14 and Appendix A) is not part of this formalization. These are proof-route changes, not restrictions on Theorem 1.3.

## Reproduce

Lean is pinned to `leanprover/lean4:v4.36.0-rc2`; the manifest pins mathlib at `9d581dfff2e41de989072ea63abf3daf69311520` and records every transitive dependency. With Elan, Git, and Python 3 installed:

```sh
lake exe cache get
lake build PathEnergy Solution
bash scripts/check-proof.sh
```

On Linux with `bubblewrap` available and usable, run `bash scripts/verify-comparator.sh` after fetching the mathlib cache. It runs the pinned toolchain’s Comparator with Lean’s kernel and the independent `con-ron` kernel; it does not modify the submitted `comparator.json`. The two GitHub workflows exercise these checks separately. The optional Python generator for the Bernstein expressions is not needed for any build or proof check.

For [Palomar submission](https://palomar-registry.org/how-to-submit), use the [submission form](https://submit.palomar-registry.org/) and the full SHA of the verified public commit. The project, Comparator configuration, and `formalization.yaml` are all at the repository root. The repository is not itself a Palomar registration.

The Lean code is distributed under the [Apache License 2.0](LICENSE). Cite the mathematical result as Yinchen Liu and Quanyu Tang, *Path-Minimality of p-Energy for Connected Graphs*, arXiv:2605.22730v3, Theorem 1.3.
