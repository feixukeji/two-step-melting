# Paper and Lean results

Names in the table are relative to `Melting` unless they start with `Orientation`.
The statements are in [`Statement.lean`](Melting/Statement.lean) and
[`StatementFine.lean`](Melting/StatementFine.lean).

| Paper | Result or definition | Source |
| --- | --- | --- |
| Theorem 1 | `two_step_melting : Theorem1` | [Assembly](Melting/Assembly.lean) |
| §2, local Burgers vector and integer gauges | `Q`, `energy`, `gaugeM`, `gaugeN` | [Model](Melting/Model.lean) |
| §3, comparison of correlations | `comparisons` | [Pinning](Melting/Pinning.lean) |
| §4, upper bounds without disclinations | `u` | [Shift](Melting/Upper/Shift.lean) |
| §§5–6, lower bounds | `l` | [Result](Melting/Lower/Result.lean) |
| §7, liquid | `Hot.liquid` | [Hot](Melting/Hot.lean) |
| §8, Gibbs states and boundaries | `volume`, `boundaries` | [Volume](Melting/Infinite/Volume.lean), [Boundary](Melting/Boundary.lean) |
| Theorem 2 | `fine : Theorem2` | [Result](Melting/Fine/Result.lean), [Common constants](Melting/Fine/Common.lean) |
| §9, positive position correlation and exponential bound | `Fine.position` | [Position](Melting/Fine/Position/Result.lean) |
| §9, zero-strain Hessian | `Fine.elastic` | [Strain](Melting/Fine/Strain/Result.lean) |
| §§9, 11, diverging side lengths and arbitrary translations | `Fine.BoxLimit.uniform`, `Fine.BoxLimit.along` | [Lengths](Melting/Fine/Lengths.lean) |
| §10, angular lower bound | `Fine.six_lower` | [Lower](Melting/Fine/Lower/Result.lean) |
| §10, angular upper bound | `Fine.six_upper` | [Upper](Melting/Fine/Upper/Result.lean) |
| §11, structure factor at fixed wave vector | `Fine.spectrum_limit`, `Fine.bulk_bound`, `Fine.bulk_zero` | [BoxLimit](Melting/Fine/BoxLimit.lean) |
| §11, transverse component | `Fine.transverse` | [Transverse](Melting/Fine/Transverse.lean) |
| §11, off-diagonal terms in the longitudinal and transverse frame | `Fine.polarization_bound`, `Fine.rank_one` | [Polarization](Melting/Fine/Polarization.lean), [Direction](Melting/Fine/Direction.lean) |
| §11, bounds on the coefficient | `Fine.chi_bounds` | [Susceptibility](Melting/Fine/Susceptibility.lean) |
| §11, convergence of the longitudinal coefficient | `Fine.oscillation`, `Fine.scalar_limit` | [Scalar result](Melting/Fine/Scalar/Result.lean), [Direction](Melting/Fine/Direction.lean) |
| (1.10), full matrix and paths with a limiting direction | `Fine.directional_limit`, `Fine.Formula.remainder`, `Fine.Formula.along` | [Direction](Melting/Fine/Direction.lean), [Paths](Melting/Fine/Paths.lean) |
| §11, active face count and normalization of the two real tests | `Fine.box_face_count`, `Fine.component_normalization` | [Identification](Melting/Fine/Identification.lean) |
| (11.11), supremum over finite boxes | `Fine.form_bulk`, `Fine.intensity` | [BoxLimit](Melting/Fine/BoxLimit.lean) |
| (11.12), convergent series | `Fine.box_formula`, `Fine.chi_eq`, `Fine.chi_tail` | [Formula](Melting/Fine/Formula.lean) |
| (1.10) with the coefficient in (11.12) | `fine_formula : Fine.ExplicitSpectrum` | [Result](Melting/Fine/Result.lean), [Common](Melting/Fine/Common.lean) |
| Uniqueness of the coefficient in (1.10) | `Fine.Formula.unique` | [Identification](Melting/Fine/Identification.lean) |

## Conventions for Theorem 2

- The cost `w` is fixed before the threshold and the constants in the exponential error. The position estimate holds for every nonzero reciprocal vector with those same constants. `Fine.depth` is the infimum of Euclidean distances to exterior lattice sites.
- `Gα₀ w β 6` uses the real frequency 6 in the sector with no disclinations. The lower prefactor depends on `w, β`. Only the upper estimate uses `Bulk δ`: `0 < δ ≤ 1`, `radius x y ≥ 1`, and both distances to the exterior are at least `δ * radius x y`. Its prefactor may also depend on `δ`.
- `Fine.box x n` has `n+1` sites on each side. `Fine.BoxLimit` permits a different lower corner for each side length. The strain matrix is fixed, and the derivative is taken at zero in each finite box.
- [`Orientation.qHat`, `Orientation.S` and `Orientation.freeEnergy`](Orientation/Statement.lean) use physical coordinates. `qHat` sums with the positive Fourier phase at each face center. `S` divides the second moment by the number of sites, and the free energy is `-log Z / (β * Λ.card)`.
- For every `w, β > 0`, the structure factor has a volume limit at all `k`, with `0 ≤ S(k) ≤ I/(β*w)` in the order of Hermitian matrices. `Fine.transverse` uses `1536 / min (1/2) w` for the constant in the transverse bound. For small positive `β`, `Fine.chi_bounds` also bounds `β*w` times the longitudinal component from below by `1 - C*exp(-c/β) - 384*Orientation.sq k` for every nonzero `k`.
- In (11.11) the extra row and column separate the active bonds and faces of translated boxes. `Fine.power` is the unnormalized second moment. `Fine.a w β m` is `β*w` times the supremum of this moment divided by `(n+2)²` over boxes with `n+1` sites per side and `0 < ‖k‖ ≤ 1/(m+1)`. Here `‖k‖` is the maximum norm on Cartesian coordinates. The direction uses Euclidean length. The series (11.12) sums nonnegative differences of successive suprema.

## Directional limit in §12.1

The following names are relative to `Melting.Fine.Scalar`. The proof works at fixed sufficiently small positive inverse temperature. The expansion (11.10) and its geometric remainder are separate results of the written proof.

| Step | Lean | Source |
| --- | --- | --- |
| Positive inverse temperature threshold for each fixed core cost | `Gas.warm_exists` | [Temperature](Melting/Fine/Scalar/Temperature.lean) |
| Local potential and uniform bounds on its derivatives | `Gas.match_potential`, `Gas.tail_budget` | [Match](Melting/Fine/Scalar/Match.lean), [Budget](Melting/Fine/Scalar/Budget.lean) |
| Error of the Bellman recursion and convergence of the second derivative | `Noise.error`, `Noise.response_limit` | [Step](Melting/Fine/Scalar/Step.lean), [Response](Melting/Fine/Scalar/Response.lean) |
| The Gibbs second moment and the two real plane waves | `Gas.Warm.actual_limit`, `Gas.Warm.time_limit` | [Corrector](Melting/Fine/Scalar/Corrector.lean), [Identification](Melting/Fine/Scalar/Identification.lean) |
| Mean longitudinal projection and multiplication by a wave | `Gas.Warm.face_projection`, `Gas.Warm.propagate`, `Gas.Warm.modulate` | [LongWave](Melting/Fine/Scalar/LongWave.lean), [Propagation](Melting/Fine/Scalar/Propagation.lean), [Feedback](Melting/Fine/Scalar/Feedback.lean) |
| Bilinear form for the inverse response | `Gas.Warm.coefficient_inverse`, `effective` | [Identification](Melting/Fine/Scalar/Identification.lean), [Averaging](Melting/Fine/Scalar/Averaging.lean) |
| Rotation invariance and comparison of two wave vectors | `coefficient_R`, `averaged_error`, `vanishing` | [Symmetry](Melting/Fine/Scalar/Symmetry.lean), [Averaging](Melting/Fine/Scalar/Averaging.lean) |
