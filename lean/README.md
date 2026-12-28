# Two-step melting in Lean 4

This is the Lean 4.34.1 project for [*Two-step melting of a two-dimensional crystal*](../main.pdf). It uses the Mathlib revision in `lake-manifest.json`. The [coverage table](COVERAGE.md) links the paper to the corresponding Lean results.

## Where to start

- [`Melting/Model.lean`](Melting/Model.lean) defines the coupled model with slips and integer angular lifts. It uses the lattice, displacements and slips of [`Orientation/Statement.lean`](Orientation/Statement.lean).
- [`Melting/Statement.lean`](Melting/Statement.lean) states `Theorem1`. [`Melting/StatementFine.lean`](Melting/StatementFine.lean) states `Theorem2`.
- [`Melting/Assembly.lean`](Melting/Assembly.lean) proves `theorem two_step_melting : Theorem1`.
- [`Melting/Fine/Result.lean`](Melting/Fine/Result.lean) proves `theorem fine : Theorem2` and `theorem fine_formula : Fine.ExplicitSpectrum`. All three theorems are in the `Melting` namespace and have no additional hypotheses.
- [`Audit.lean`](Audit.lean) checks every declaration in each imported `Melting` and `Orientation` module. It includes private and generated declarations and rejects any axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`. [`axioms.txt`](axioms.txt) records the results.

## Theorem 1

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

### Proof

| Section of the paper | Lean result | Files |
| --- | --- | --- |
| 3 | `comparisons` | `TwoCopy`, `Monotone`, `Finite`, `Pinning`, `PathLower`, `Tree` |
| 4 | `u` | `Upper/` |
| 5 and 6 | `l` | `Lower/` |
| 7 | `Hot.liquid` | `Hot*`, `Liquid`, `Flow*` and the files they import |
| 8 | `volume`, `boundaries` | `Infinite/`, `Boundary`, `Interface` |

`Melting/Blocks.lean` states these parts as propositions `U`, `L`, `H`, `Volume` and `Comparisons`. `Assembly.lean` supplies a proof of each, so `two_step_melting` has no hypotheses. Section 12.1 of the paper describes where the formal proof differs from the written one. The modules under `Orientation/` come from the formal proof in the [low-temperature paper](https://doi.org/10.5281/zenodo.25662052).

## Theorem 2

Fix the quadratic core cost $w_0>0$ and forbid disclinations. The constants $b,C,c$ are chosen before $0<\beta\le b$. Write $\varepsilon=C\exp(-c/\beta)$, $A=\sqrt3/2$ and $\eta_0=18/(\pi A w_0\beta)$.

| Proposition in `Melting.Fine` | Content |
| --- | --- |
| `Position` | Strict positivity and an upper bound of $C\exp[-c\min(r,d_x+d_y)/\beta]$ for every nonzero reciprocal vector |
| `SixLower`, `SixUpper` | Lower and upper power bounds with exponents $\eta_0$ and $(1-\varepsilon)\eta_0$. Only the upper bound requires bulk clearance. |
| `Elastic` | Twice continuous differentiability in each box, and a zero limit for the second derivative at zero strain for every matrix |
| `Spectrum` | Volume limit at fixed nonzero small $k$, the direction-dependent leading matrix, $1-\varepsilon\le\chi_\beta\le1$, and a transverse bound of $C\lvert k\rvert^2/\beta$ |

### Structure factor

The volume limit exists at every positive temperature and every wave vector. The two-copy inequality gives a comparison with independent translates of a smaller box. One empty row and column between copies suffice, so the limit of each spectral quadratic form is the supremum in (11.11). At $k=0$ the structure factor vanishes in every finite box.

For small fixed $\beta$, let $e=k/\lvert k\rvert$ and $b(k)=\beta w_0 e^t S(k)e$. A discrete Airy stress bounds the transverse component. Polarization then reduces (1.10) to the convergence of $b(k)$ as $k$ tends to zero through nonzero vectors. The [finite-step proof](Melting/Fine/Scalar/Result.lean) uses independent random signs, a Bellman recursion and its linearization. The time step tends to zero in a fixed box before the volume limit. Averaging over three lattice rotations gives a common estimate for two small wave vectors, even when their directions differ. This proves `Fine.oscillation`. Section 12.1 describes the argument.

[`fine_formula`](Melting/Fine/Result.lean) identifies the coefficient with [`Fine.chi`](Melting/Fine/Formula.lean) from (11.12) and gives the exact tail of the series. Its terms use suprema of finite-box moments. The paper also gives the random Hessian expansion (11.10) and a geometric bound for its tail. That expansion is outside the Lean proof.

## Build

With [elan](https://github.com/leanprover/elan) installed and network access for the Mathlib cache:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

With a prebuilt Mathlib cache and an empty project build directory, four single-threaded Lean processes compiled all 484 local modules in 18 minutes 40 seconds. This includes 386 `Melting` modules (counting the root) and 98 `Orientation` modules. The separate audit took 8 seconds.

The [audit log](axioms.txt) contains 10,570 declaration entries, including 7,956 theorem entries. There are 10,531 distinct names: different modules can generate the same equation lemma. All occurrences of each such lemma have the same axiom list.

## License

[Apache License 2.0](../LICENSE).
