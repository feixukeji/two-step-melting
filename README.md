# Two-step melting of a two-dimensional crystal

Xulei Sun, Yale University · xulei.sun@yale.edu

[Paper, version 3](main.pdf) · [LaTeX source](main.tex) · [Numerical checks](verification/) · [Lean proofs](lean/README.md) · [Coverage](lean/COVERAGE.md)

A triangular lattice crystal has lattice-valued slips and integer changes of angular lift. Dislocations and disclinations enter the same local Burgers vector. The energy uses linearized elasticity. The angular character has frequency $2\pi/\sqrt{3}$.

**Theorem 1** (page 3) gives three open temperature intervals at one fixed pair of finite core energies. The estimates hold uniformly in the bulk of boxes with fixed exterior and in translation-invariant Gibbs states obtained from these boxes.

| Increasing temperature | Position | Orientation |
| --- | --- | --- |
| Solid | Two-sided power bounds | Long-range order |
| Hexatic | Exponential upper bound | Two-sided power bounds |
| Liquid | Exponential upper bound | Exponential decay |

The correlations are nondecreasing in inverse temperature at fixed energies. The two orientational thresholds are positive, finite and strictly separated. The bounds leave gaps between the three intervals. With disclinations forbidden, a hexatic persists at sufficiently small inverse temperature $\beta$ even with $\beta w_0$ fixed at any finite positive value.

**Theorem 2** (page 4) treats the high-temperature Ariza–Ortiz crystal at fixed $w_0$, without disclinations. The position correlation is positive and decays exponentially. Both logarithmic slopes for the sixfold correlation have leading term $18/(\pi A\beta w_0)$ with exponentially small relative error. A unique exponent at fixed temperature remains open. The elastic response vanishes when we take the second derivative at zero strain in the box and then increase the volume.

For the Burgers structure factor we first take the volume limit at fixed $k$, then let $k$ tend to zero. The leading matrix is $\chi_\beta kk^t/(\beta w_0\lvert k\rvert^2)$. Section 11 gives two series for $\chi_\beta$: (11.10) uses the covariance expansion, and (11.12) uses finite-box second moments.

The low-temperature paper is available on [Zenodo](https://doi.org/10.5281/zenodo.25662052).

## Build

Use pdfLaTeX from TeX Live 2024. The source is self-contained.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

## Lean proofs

Both theorems are proved in Lean 4.34.1 with Mathlib. Import `Melting` for the following results, all without additional hypotheses.

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem 1 | [`Melting.Theorem1`](lean/Melting/Statement.lean) | [`Melting.two_step_melting`](lean/Melting/Assembly.lean) |
| Theorem 2 | [`Melting.Theorem2`](lean/Melting/StatementFine.lean) | [`Melting.fine`](lean/Melting/Fine/Result.lean) |
| (1.10) with the coefficient from (11.12) | [`Melting.Fine.ExplicitSpectrum`](lean/Melting/Fine/Common.lean) | [`Melting.fine_formula`](lean/Melting/Fine/Result.lean) |

The [coverage table](lean/COVERAGE.md) links the proofs to the paper. Section 12.1 explains the finite-step argument used in Lean for the directional limit. The random Hessian series (11.10) is proved separately in the paper. [`Audit.lean`](lean/Audit.lean) checks the transitive axiom dependencies of each local declaration. The [audit log](lean/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` as axioms.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

This needs the Lean toolchain manager (elan) and network access for the Mathlib cache.

## Reproduce the checks

The reference environment used Python 3.11.11, NumPy 2.3.5, SciPy 1.17.1 and Numba 0.65.0. Run from the repository root. The loop compares standard output with the supplied reference for each program.

~~~sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cd verification
result=$(mktemp -d)
for name in checks stress star phases exact
do
    python -B "$name.py" > "$result/$name.out"
    diff -u "$name.out" "$result/$name.out"
done
~~~

| Program | What to check | Reference |
| --- | --- | --- |
| [checks.py](verification/checks.py) | Gauge transformations, stress identity, local estimate, triangular extension and tilted convolution at $K=2,10$ | [Output](verification/checks.out) |
| [stress.py](verification/stress.py) | Twelve integer lifts in Section 7.2 and norms of discretized potentials with a constant patch | [Output](verification/stress.out) |
| [star.py](verification/star.py) | Coupled one-site sum through squared charge size eight, including 245216 configurations with disclinations | [Output](verification/star.out) |
| [phases.py](verification/phases.py) | Finite-box bounds at three temperatures, keeping the core energies fixed | [Output](verification/phases.out) |
| [exact.py](verification/exact.py) | One-site sum without disclinations through squared charge size 22, and the free symbols in Sections 10–11 | [Output](verification/exact.out) |

[grid.py](verification/grid.py) constructs the common geometry. All checks are deterministic. The entry nan for the conditional probability at infinite disclination cost means the conditioning event has probability zero. The tilt test uses a finite Fourier grid. Truncation bounds exclude floating-point roundoff. Library changes can affect the last digits, especially residuals and sparse linear solves. The proofs use no numerical input.

### How to read the finite-box output

The box has $36^2$ free sites. The costs are $w_0=5$ and $E_d=2\cdot10^6$. The position test uses $v=4\pi b_1$ on a straight row. Each source is at least $0.8r$ from the exterior. The three inverse temperatures were chosen for finite computations. They are not estimates of the transition temperatures.

At $\beta=40$ the program integrates the zero-charge phonons. With $x=\exp[-\beta\min(w_0,E_d)/2]$ the absolute error from the other sectors is bounded by
$2[((1+x)/(1-x))^{3|\mathcal F|}-1]$.
This follows by dropping neutrality and bounding the three integer coordinates per face by geometric sums.

At $\beta=0.002$ use the zero-disclination precision $H=P^*P+2w_0 C^*C$, angular row $G$, $f=GH^{-1}G^t/2$, $b=CH^{-1}G^t$, $L=CC^*$ and $z=u+2w_0 b$ with $Lu=b$. Pin one value of $u$. Here $C$ denotes circulation. Then $T=L(I+2w_0L)^{-1}$ is a graph Laplacian and $Tz=b$. Indeed $(I+2w_0L)^{-1}$ preserves positivity by the minimum principle and fixes constants. Each source-free current is $j=C^*h$ with reciprocal lattice heights obtained by dual integration. Since $P^*P\preceq I$,

$$
j^tH^{-1}j\ge h^tTh,\qquad
|j^tH^{-1}G^t|=|h^tTz|\le(\operatorname{diam}z/\ell)h^tTh ,
\qquad \ell=4\pi/\sqrt3 .
$$

For the second inequality each nonzero height difference has length at least $\ell$. Set $\eta=1-2\operatorname{diam}z/\ell$, $S=\ell^2/[2\beta(1+12w_0)]$ and $D(s)=2\log[(1+e^{-s/2})/(1-e^{-s/2})]$. Equation (9.1) gives a negative log angular correlation between $f/\beta-|E|D(\eta S)$ and $f/\beta$ before restoring disclinations. The lower endpoint drops the current constraint and uses a geometric sum on each reciprocal coordinate. At fixed $c$ the shifted Gaussian sum in $B$ is largest at zero shift by periodization. Thus the omitted sectors change a correlation by at most $2[((1+x)/(1-x))^{|\mathcal F|}-1]$ with $x=e^{-\beta E_d}$. The program allows an extra $10^{-8}$ in the upper bound on the negative log and uses monotonicity for the lower bound.

For position, reserve half the current cost for the minimum length $r$ and sum the rest without constraints. This gives $Sr/2-|E|D(S/2)$ as a lower bound on the negative log. At $\beta=5\cdot10^{-10}$ use (7.1)–(7.2) for both observables. The explicit site sources require at least $r$ nonzero edges. Each nonzero frequency retains at least $5/6$ of its length after the angular shift. Again reserve half the cost and sum the rest geometrically. The reverse bounds use (3.1) with the straight longitudinal path for position and the invariant difference in (6.2) for orientation. Adding the squared interior angles in the real inverse problem fixes a gauge, since the angles can be set to zero without changing the energy or the test.

## Licenses

The paper and its LaTeX source are licensed under [CC BY 4.0](LICENSE-paper.md). The Lean project, the verification programs, reference output and repository documentation are licensed under the [Apache License 2.0](LICENSE).
