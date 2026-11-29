# Full-domain Lean development

The development branch starts from v1.0.0. Bundles 05 and 06 prove the
all-horizon bounds on [1, 6/5] and [6/5, 7/5].

## Bundle 05

The finite prefix covers one-based horizons 1 through 5. The startup certificate
bounds the potential at horizon 6. A local descent certificate applies to every
shifted orbit thereafter, and the terminal certificate bounds the objective.
The public theorem combines these four facts in an arbitrary real inner product
space and transfers the resulting inequality back to the original orbit.

The integer replay, PSD, interpolation and target-table checkers have separate
soundness proofs. Their concrete checks use `native_decide`. The target checker
compares exact bivariate rational coefficients and checks that projection
discards only zero entries. Local startup, descent, terminal and the public
all-horizon theorem have compiled.

## Reproduction

From the repository root, run the following commands to regenerate the bundle.

```text
python -B lean/tools/export_05.py
python -B lean/tools/export_05_potential.py
python -B lean/tools/export_05_rows.py
```

From the `lean` directory, build the interval with
`lake build DrsConjecture.Certs.Interval_1_to_6_5`.
The final repository audit uses `lake build DrsConjecture` and
`lake env lean DrsConjecture/CheckAxioms.lean`.

## Bundle 06

The three delay thresholds use startup certificates at horizons 6, 7 and 8.
The terminal inequality also covers the isolated horizons preceding each
applicable descent. The public theorem is `drs_bound_interval_6_5_to_7_5`.
Regenerate the finite certificates and seven potential links by running
`export_06.py`, `export_06_potential.py`, `export_06_rows.py` and
`export_06_targets.py` under `lean/tools` in that order.

## Bundles 03 and 04

The theorem `drs_bound_interval_7_9_to_1` combines finite-horizon
certificates with two parameter cells. The potential redistributes function
values and includes a squared-gradient correction at the bridge.

## Bundles 07 and 08

Thirteen finite-horizon certificates cover the early iterates together
with the analytic two-step bound at the golden ratio. Four subcells each
use a startup and 35 consecutive bridges. A common chain of 19 more
bridges joins them to the common descent and terminal estimates.
Each bridge module carries the integer tables and their local semantic
proof. Each subcell's `Chain.lean` applies the local results to shifted orbits.

From the repository root, run these generators in order:

```text
python -B lean/tools/export_remaining_finite.py
python -B lean/tools/export_07_08_potential.py
python -B lean/tools/export_later_rows.py 07 08
python -B lean/tools/export_later_targets.py 07 08
python -B lean/tools/export_golden_glue.py
```

## Small relaxation

The endpoint cover uses 440 time intervals over a mesh of 1,456 rational
points, with an analytic continuation beyond time 128. The two middle
bands use 5,548 and 1,512 triangular-budget cells. The star band uses
2,978 finite prefix cells and 100 Bernstein control matrices: three per
interval at horizons 10 through 42, and one at horizon 9 for λ = 1/3.

`SmallRelaxationEnergy` retains both nonnegative interpolation slacks in
the local energy identity. `SmallRelaxationTaper` clips the cutoff to
`min(τ, 2+2T)`, proving that the short-time loss is at most 1/25.
The endpoint and first middle band have enough budget margin for the
resulting factor 25/24.

Regenerate the two sets of small-relaxation leaves with
`python -B lean/tools/export_small_numerics.py` and
`python -B lean/tools/export_star_startup.py`.
