# Lean 4 + Mathlib Formalization (`DrsConjecture`)

This directory contains the **Lean 4 + Mathlib formalization** of the core dimension-free functional analysis, Hilbert-space kernel soundness, closed-form boundary theorems, global sharpness construction, universal infinite-tail descent machinery, pure-kernel reflective integer certificate engine, and the first two complete all $`N`$ interval proofs ($`\lambda \in [\frac{1}{3}, \frac{2}{3}]`$ and $`\lambda \in [\frac{2}{3}, \frac{7}{9}]`$) for Abbaszadehpeivasti–Zamani Conjecture 5.1 (`arXiv:2509.06676v2`).

All modules compile cleanly under **`leanprover/lean4:v4.28.0`** with **zero `sorry`**:
- All **17 core/engine theorems** depend **only on the three standard axioms** (`[propext, Classical.choice, Quot.sound]`).
- The **2 end-to-end all-`N` interval theorems** (`drs_bound_interval_1_3_to_2_3`, `drs_bound_interval_2_3_to_7_9`) additionally use `native_decide` strictly on the 20 concrete integer certificate leaf checks (`[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]`).
- Remaining regimes (`(0, 1/3]` and `[7/9, φ]`) are fully certified in exact rational arithmetic by `../tiny_kernel.py` and `../verify_all.py`; their Lean 4 certificate replay and top-level `conjecture_5_1` assembly are planned for a future release.

---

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
| [`DrsConjecture.lean`](./DrsConjecture.lean) | Root library importing all 11 verified modules. |
| [`DrsConjecture/CheckAxioms.lean`](./DrsConjecture/CheckAxioms.lean) | Axiom audit checking all 19 exported theorems via `#print axioms`. |

---

## Architecture: Lean 4 Formalization + Pure Stdlib Exact Replay

- **In Lean 4 (`./`)**: Every dimension-free functional/operator setup, gauge reduction, Gram/Bernstein/Positivstellensatz soundness theorem, $`N = 1`$ theorem, $`N = 2`$ golden-ratio corner theorem, 1D global tightness & 2D sharpness theorems, all three universal algebraic infinite-tail descent + induction theorems, the pure-kernel integer Bareiss/Bernstein certificate replay engine, and complete all $`N`$ interval proofs covering $`\lambda \in [\frac{1}{3}, \frac{7}{9}]`$ are **formally verified in Lean 4**.
- **In Python Stdlib (`../tiny_kernel.py` and `../verify_all.py`)**: All finite-horizon matrix certificates and numerical/grid envelope bounds across the full parameter rectangle $`(0, 2\sqrt{2}-1] \times (0, \frac{1+\sqrt{5}}{2}]`$ (all 275 JSON certificate bundles in `../certificates/`, including all 159 rational `LDL^T` corner bridges in `07`/`08`, plus the 33 Bernstein star-startup matrices and `(0, 1/3]` prefix/envelope checks) are verified in **exact unbounded-precision rational arithmetic (`fractions.Fraction`) and exact `MVPoly` polynomial arithmetic** with zero floating-point tolerances and zero external dependencies.

---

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

### Observed Axiom Audit Output (`lake env lean DrsConjecture/CheckAxioms.lean`)

```text
'DrsConjecture.drs_one_step_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.drs_two_step_golden_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.drs_global_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.gramQuadF_nonneg_of_ldlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.gramQuad_bernstein_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.gramQuad_positivstellensatz_deg0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.gramQuad_positivstellensatz_deg2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.three_point_terminal_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.scaled_tail_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.shifted_tail_descent_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.shifted_tail_descent_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.tail_induction_V' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.tail_induction_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.gramQuad_nonneg_of_bareissPsdCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.fixedCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.correctedCert_sound_V' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.correctedCert_sound_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'DrsConjecture.drs_bound_interval_1_3_to_2_3' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
'DrsConjecture.drs_bound_interval_2_3_to_7_9' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
```
