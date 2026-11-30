# Lean formalization of Conjecture 5.1

The library uses Lean and Mathlib v4.28.0. The public statements are in
[MainTheorem.lean](./DrsConjecture/MainTheorem.lean). For paper horizon
`N ≥ 1`, the final proximal point is `O.y (N-1)`. The objective gap is bounded by
`‖O.w 0 - O.wStar‖² / (4 * γ * (1 + (N-1) * λ))`.

The compiled public theorems are `DrsConjecture.conjecture_5_1` and
`DrsConjecture.rppa_golden_ratio_bound`. They cover every
`0 < γL ≤ 2√2−1`, `0 < λ ≤ (1+√5)/2` and integer `N ≥ 1`. For RPPA,
the stepsize γ is any positive real.

## Verified Modules & Key Theorems

| Module | Contents & Formally Proved Theorems |
| :--- | :--- |
| [`DrsConjecture/Basic.lean`](./DrsConjecture/Basic.lean) | Real Hilbert-space predicates (`IsConvexSmooth`, `IsProperConvexSubgrad`), first-`$f$`-then-`$g$` relaxed DRS orbit (`DrsOrbit`), RPPA specialization, monotonicity of smoothness bounds, and golden-ratio bounds (`phi_lt_5_3`, `phi_lt_81_50`, `golden_factor_nonneg`, `r_star_lt_373_204`). |
| [`DrsConjecture/Normalization.lean`](./DrsConjecture/Normalization.lean) | Exact tilt-and-shift gauge normalization (`CanonicalDrs`, `DrsOrbit.toCanonical`), `f`-cocoercivity and `g`-subgradient interpolation lemmas, smoothness widening (`widenSmooth`), and exact recovery of the normalized last-iterate bound (`bound_of_canonical`). |
| [`DrsConjecture/GramKernel.lean`](./DrsConjecture/GramKernel.lean) | Dimension-free Hilbert-space Gram quadratic-form kernel: nonnegativity from exact `L D Lᵀ` factorization (`gramQuadF_nonneg_of_ldlt`), Bernstein convexity in `s ∈ [0, 1]` (`gramQuad_bernstein_nonneg`), and `deg_t = 0` / `deg_t = 2` Positivstellensatz certificates (`gramQuad_positivstellensatz_deg0_nonneg`, `gramQuad_positivstellensatz_deg2_nonneg`). |
| [`DrsConjecture/OneStep.lean`](./DrsConjecture/OneStep.lean) | Universal horizon `N = 1` theorem for all `λ > 0` and all `0 < γ L ≤ 2√2 - 1` (`canonical_one_step_bound`, `drs_one_step_bound`). |
| [`DrsConjecture/TwoStepGolden.lean`](./DrsConjecture/TwoStepGolden.lean) | Horizon `N = 2` golden-ratio corner theorem across `37/25 ≤ λ ≤ (1 + √5)/2` and `0 < γ L ≤ 2√2 - 1` via exact 3-pivot `L D Lᵀ` Bernstein block positivity and the nonsmooth proximal golden block (`canonical_two_step_golden_bound`, `drs_two_step_golden_bound`). |
| [`DrsConjecture/Sharpness.lean`](./DrsConjecture/Sharpness.lean) | Global pointwise equality in 1D (`drs_global_sharpness`) across all `0 < γ L ≤ 2√2 - 1`, `0 < λ ≤ (1 + √5)/2`, and `N ≥ 1`, plus the exact 2D `N = 1` worst-case optimality gap (`drs_2d_sharpness_ratio`). |
| [`DrsConjecture/TailDeterminant.lean`](./DrsConjecture/TailDeterminant.lean) | Three-point terminal inequalities (`three_point_terminal_scaled`, `three_point_terminal_shifted`), exact 6-slack universal discrete potential step identities, concave-determinant tail descent (`scaled_tail_descent`, `shifted_tail_descent_mid`, `shifted_tail_descent_small`), and all-`N` induction (`tail_induction_V`, `tail_induction_W`). |
| [`DrsConjecture/IntLdlt.lean`](./DrsConjecture/IntLdlt.lean) | Pure-kernel fraction-free integer Bareiss PSD checker (`bareissPsdCheck`, `gramQuad_nonneg_of_bareissPsdCheck`), denominator-free integer Bernstein positivity (`polyEvalD_pos_of_bern`, `gramQuad_poly_nonneg_of_bernstein`), nullspace quotient reduction (`gramQuad_eq_reduced_of_nullvec`), and `deg_t = 0` Positivstellensatz (`gramQuad_pstell_deg0_nonneg`). |
| [`DrsConjecture/CertEngine.lean`](./DrsConjecture/CertEngine.lean) | Pure-kernel unified certificate replay engine over `CanonicalDrs`: exact integer trajectory coordinates, universal row-slack nonnegativity (`interp_row_nonneg`), fixed-horizon Bernstein checker (`checkFixedCert`, `fixedCert_sound`), and `deg_t = 0` corrected startup checker (`checkCorrectedCert`, `correctedCert_sound_V`, `correctedCert_sound_W`). |
| [`DrsConjecture/Certs/Interval_1_3_to_2_3.lean`](./DrsConjecture/Certs/Interval_1_3_to_2_3.lean) | Complete closed-loop certificate replay for `01_interval_1_3_to_2_3.json` (exported via [`tools/export_01.py`](./tools/export_01.py)): 15 integer certificates verified via `native_decide` leaf checks + full end-to-end all-`N` theorem `drs_bound_interval_1_3_to_2_3` across `λ ∈ [1/3, 2/3]`, `0 < γL ≤ 2√2 - 1`, and all real Hilbert spaces `H`. |
| [`DrsConjecture/Certs/Interval_2_3_to_7_9.lean`](./DrsConjecture/Certs/Interval_2_3_to_7_9.lean) | Complete closed-loop certificate replay for `02_interval_2_3_to_7_9.json` (exported via [`tools/export_02.py`](./tools/export_02.py)): 5 integer certificates verified via `native_decide` leaf checks + full end-to-end all-`N` theorem `drs_bound_interval_2_3_to_7_9` across `λ ∈ [2/3, 7/9]`, `0 < γL ≤ 2√2 - 1`, and all real Hilbert spaces `H`. |
| [PotentialCertificate.lean](./DrsConjecture/PotentialCertificate.lean) and [PotentialChain.lean](./DrsConjecture/PotentialChain.lean) | Bivariate polynomial replay, PSD soundness and induction over finite bridges and infinite descents. The interval modules for bundles 03 through 08 instantiate these results. |
| [SmallRelaxation.lean](./DrsConjecture/SmallRelaxation.lean) | The small-relaxation proof joins the endpoint mesh, two triangular-budget bands, finite prefixes and Bernstein star startups. |
| [LargeRelaxation.lean](./DrsConjecture/LargeRelaxation.lean) | Six closed intervals cover one third through the golden ratio. |
| [Rppa.lean](./DrsConjecture/Rppa.lean) | Embeds a relaxed proximal-point orbit into DRS with the smooth summand equal to zero. |
| [CheckAxioms.lean](./DrsConjecture/CheckAxioms.lean) | Reports the transitive axioms of the analytic estimates, certificate engines, interval theorems and public statements. |

The mathematical soundness proofs use the standard Lean axioms. Concrete
integer and rational checks use `native_decide`. Their conclusions carry
Lean's compiler-trust axioms through the final assembly. The independent
Python verifiers reconstruct the certificate identities and bounds over exact
integers and rationals. [Development and reproduction notes](./PROGRESS.md)

## Reproducing the Build & Axiom Audit

### Prerequisites

- Lean toolchain specified in [`lean-toolchain`](./lean-toolchain): `leanprover/lean4:v4.28.0` (managed via `elan`)
- Pre-built Mathlib `v4.28.0` cache

### Build Commands

1. Ensure the Mathlib `.olean` cache is populated (do **not** rebuild Mathlib from source). On Windows, if `.lake/packages/mathlib/.lake/build` is not already present locally:

```powershell
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

On POSIX shells:

```bash
lake exe cache get
```

2. Build the `DrsConjecture` library and run the axiom audit:

```bash
lake build DrsConjecture
lake env lean DrsConjecture/CheckAxioms.lean
```

For a cold build on a memory-limited machine, run `python tools/build_shards.py`
before the library build. It builds the same Lake targets in dependency order
with at most two independent local modules per batch.
