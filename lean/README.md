# Lean 4 proof of Theorem 1

This directory contains a complete formal proof of Theorem 1 of the paper, *Two-step melting of a two-dimensional crystal* ([main.pdf](../main.pdf)), in Lean 4.34.1 with Mathlib. The theorem has no hypotheses beyond those in the paper. Theorem 2 of the paper is not formalized.

## Where to start

- [`Melting/Model.lean`](Melting/Model.lean) defines the coupled model with slips and integer angular lifts. It uses the lattice, displacements and slips of [`Orientation/Statement.lean`](Orientation/Statement.lean).
- [`Melting/Statement.lean`](Melting/Statement.lean) states the theorem as the proposition `Theorem1`.
- [`Melting/Assembly.lean`](Melting/Assembly.lean) proves `theorem two_step_melting : Theorem1`.
- [`Audit.lean`](Audit.lean) prints the axioms of the theorem and of its five parts. Its output is in [`axioms.txt`](axioms.txt). All of them depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

## The statement

`Theorem1` is the conjunction of four propositions.

| Lean | Content |
| --- | --- |
| `FiniteComparison` | Finite-box correlations are positive and nondecreasing in inverse temperature at fixed costs, with and without disclinations |
| `PhaseDiagram` | At one pair of finite costs: the solid, hexatic and liquid bounds on three open temperature intervals, a translation-invariant Gibbs state with the same bounds on each, broken rotations in the solid, and the inequalities for the two orientational boundaries |
| `FixedCost₀` | Without disclinations, at fixed core cost: solid at low and hexatic at high temperature |
| `FixedK₀` | Without disclinations, at fixed dimensionless core cost: hexatic for all small inverse temperatures, with a threshold uniform on bounded intervals of the cost |

| Paper | Lean |
| --- | --- |
| Integer changes of variables (1.4) | `gaugeM`, `gaugeN` |
| Local Burgers vector, disclination charge, energy | `Q`, `c`, `energy` |
| Angular coordinate and the two characters | `Ω`, `theta`, `pos` |
| Finite-box expectation, one representative per gauge orbit | `expect`, `draw`, `ref` |
| Correlations with disclinations | `Gθ`, `Gv` |
| Correlations without disclinations | `Gα₀`, `Gv₀` |
| Pairs in the bulk | `Bulk` |
| Power bounds, exponential decay | `Power`, `ExpUpper` |
| Decay rate, long-distance infimum and the two boundaries | `m`, `o`, `βliq`, `βord` |
| Gibbs states, translation invariance, broken rotations | `Gibbs`, `TI`, `Broken` |

## The proof

| Section of the paper | Lean result | Files |
| --- | --- | --- |
| 3 | `comparisons` | `TwoCopy`, `Monotone`, `Finite`, `Pinning`, `PathLower`, `Tree` |
| 4 | `u` | `Upper/` |
| 5 and 6 | `l` | `Lower/` |
| 7 | `Hot.liquid` | `Hot*`, `Liquid`, `Flow*` and the files they import |
| 8 | `volume`, `boundaries` | `Infinite/`, `Boundary`, `Interface` |

`Melting/Blocks.lean` states these parts as propositions `U`, `L`, `H`, `Volume` and `Comparisons`. `Assembly.lean` supplies a proof of each, so `two_step_melting` has no hypotheses. Section 12.1 of the paper describes where the formal proof differs from the written one. The modules under `Orientation/` come from the formal proof in the [low-temperature paper](https://doi.org/10.5281/zenodo.25662052).

## Build

With [elan](https://github.com/leanprover/elan) installed and network access for the Mathlib cache:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

With the prebuilt Mathlib cache the 342 modules compile in about 25 minutes with three single-threaded Lean processes.

## License

[Apache License 2.0](../LICENSE).
