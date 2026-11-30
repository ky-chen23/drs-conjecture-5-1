# Exact Non-Ergodic Convergence Rate of Relaxed Douglas–Rachford Splitting

[![Exact Verification & Lean 4 Build](https://github.com/ky-chen23/drs-conjecture-5-1/actions/workflows/verify.yml/badge.svg)](https://github.com/ky-chen23/drs-conjecture-5-1/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24658664.svg)](https://doi.org/10.5281/zenodo.24658664)

**A Self-Contained, Exact Rational Computer-Assisted Proof of Abbaszadehpeivasti–Zamani Conjecture 5.1**

[中文导读 (Chinese Overview)](./README_zh.md) · [Technical Report (PDF)](./paper/drs_conjecture_5_1.pdf) · [Unified Mathematical Proof](./proof/01_main_theorem_and_proof.md) · [Tightness & Obstacles](./proof/02_tightness_and_obstacles.md) · [Literature & Scope](./proof/03_literature_and_scope.md)

---

## Main Theorem

Let $`\mathcal{H}`$ be any real Hilbert space (in particular $`\mathbb{R}^d`$ for any $`d \ge 1`$), let $`f : \mathcal{H} \to \mathbb{R}`$ be convex and $`L`$-smooth ($`L > 0`$), let $`g : \mathcal{H} \to \mathbb{R} \cup \lbrace +\infty\rbrace`$ be proper, closed, and convex, and let $`s \in \arg\min_{x \in \mathcal{H}} \lbrace F(x) := f(x) + g(x)\rbrace`$. For any initial point $`w_1 \in \mathcal{H}`$, stepsize $`\gamma > 0`$, and relaxation parameter $`\lambda > 0`$, consider the **first $`f`$, then $`g`$** relaxed Douglas–Rachford splitting (DRS) iteration

```math
x_k = \mathrm{prox}_{\gamma f}(w_k), \qquad
y_k = \mathrm{prox}_{\gamma g}(2x_k - w_k), \qquad
w_{k+1} = w_k + \lambda(y_k - x_k).
```

**Theorem (Resolution of [Conjecture 5.1](https://arxiv.org/html/2509.06676v2#S5) / PDF Conjecture 2 of Abbaszadehpeivasti & Zamani, `arXiv:2509.06676v2`, plus both closed upper endpoints).**  
For every stepsize-smoothness product and relaxation parameter in the half-closed rectangle

```math
0 < \gamma L \le 2\sqrt{2} - 1, \qquad 0 < \lambda \le \frac{1 + \sqrt{5}}{2},
```

and for **every integer $`N \ge 1`$**,

```math
F(y_N) - F(s) \le \frac{\|w_1 - s - \gamma\nabla f(s)\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

- **Global sharpness**: Attained with exact equality at every $`(\gamma, L, \lambda, N)`$ in 1D by $`f \equiv 0`$, $`g(z) = \frac{R}{2\gamma[1 + (N-1)\lambda]}|z|`$, $`w_1 = R`$, $`s = 0`$.
- **Sharp boundary thresholds**: For $`\gamma L > 2\sqrt{2} - 1`$, a 2D quadratic-plus-subspace problem violates the bound already at $`N = 1`$ with worst-case ratio $`\frac{(1 + \gamma L)^2}{8} > 1`$; for $`\lambda > \frac{1 + \sqrt{5}}{2}`$, a 1D nonsmooth reflection problem violates the bound at $`N = 2`$ even when $`f \equiv 0`$.
- **Immediate corollary for Relaxed Proximal Point Algorithm (RPPA)**: Setting $`f \equiv 0`$ (which is $`L`$-smooth for every $`L > 0`$) establishes the exact last-iterate objective bound $`g(y_N) - g(s) \le \frac{\Vert w_1 - s\Vert^2}{4\gamma[1 + (N-1)\lambda]}`$ for **all** $`\gamma > 0`$, **all** $`0 < \lambda \le \frac{1 + \sqrt{5}}{2}`$, and **all** $`N \ge 1`$ in any real Hilbert space, extending Wang–Ma–Yang–Zhou (2024, `arXiv:2410.08890`, $`\lambda \le \sqrt{2}`$) up to the sharp golden-ratio limit.

---

## One-Command Exact Verification

The proof uses **zero floating-point tolerances**, **zero SDP solvers**, and **zero third-party Python libraries**. Every inequality multiplier, polynomial identity, Bernstein control matrix, outward-rounded small-relaxation sum, and pivoted $`P M P^\top = L D L^\top`$ positive-semidefinite factorization is verified purely in the **Python standard library** using **exact unbounded-precision rational arithmetic** (`fractions.Fraction`) and **exact multivariate polynomial arithmetic** (`MVPoly`).

### Requirements

- Python `>= 3.10` (**standard library only**; zero external packages required in [`requirements.txt`](./requirements.txt))
- Optional (for the Lean 4 formalization): Lean 4 `v4.28.0` + Mathlib `v4.28.0` (see [`./lean/README.md`](./lean/README.md))

### Option A: Minimal Standalone Micro-Kernel (~163s)

To independently replay **every matrix certificate** in [`./certificates/`](./certificates/) from scratch in a single zero-dependency ~260-line script:

```bash
python -B tiny_kernel.py
```

Observed verification summary: `Verified 275 certificates, 763 PSD matrices, 13522 exact pivots via pure LDL^T` (`162.68s`).

### Option B: Full Master Verifier (`verify_all.py`, ~257s)

```bash
python -B verify_all.py
```

Running `verify_all.py` executes all six verification stages end-to-end (`256.66s`) and writes a deterministic machine-readable audit report to [`audit_summary.json`](./audit_summary.json):

1. **Global partition & rational stepsize cap check**: Verifies exact endpoint tiling of $`(0, \frac{1+\sqrt{5}}{2}]`$ across all 11 $`\lambda`$-regimes and confirms $`(1 + \rho)^2 > 8`$ ($`\rho > 2\sqrt{2}-1`$) for every rational smoothness cap $`\rho \in \lbrace \frac{64}{35}, \frac{11}{6}, \frac{373}{204}\rbrace`$.
2. **Horizon $`N = 1`$**: Exact `MVPoly` verification of the closed-form 6-slack + 3-square identity up to $`2\sqrt{2} - 1`$ and the 2D boundary sharpness construction.
3. **Small under-relaxation $`(0, \frac{1}{3}]`$**: Outward-rounded rational integral/triangular envelopes on $`(0, \frac{1}{64}]`$, $`[\frac{1}{64}, \frac{1}{20}]`$, $`[\frac{1}{20}, \frac{1}{14}]`$, plus 2,978 finite-prefix cells, 33 quadratic Bernstein variational star-startup intervals ($`m(\lambda) = \lceil 3/\lambda \rceil \in \lbrace 9,\dots,42\rbrace`$ with all **100 Bernstein control matrices** certified via exact rational pivoted `LDL^T`), and exact polynomial shifted tail on $`[\frac{1}{14}, \frac{1}{3}]`$.
4. **Mid under-relaxation & final gap $`[\frac{1}{3}, 1]`$**: Scaled potential $`V_i`$ on $`[\frac{1}{3}, \frac{2}{3}]`$, shifted potential $`W_i`$ on $`[\frac{2}{3}, \frac{7}{9}]`$, exact polynomial three-point terminal Schur complement, and the function-value redistributed 2-parameter compatible potential $`U_k^{(p, q)}`$ closing $`[\frac{7}{9}, \frac{8}{9}]`$ and $`[\frac{8}{9}, 1]`$.
5. **Over-relaxation & golden-ratio corner $`[1, \frac{1+\sqrt{5}}{2}]`$**: 7-feature over-relaxed potential $`U_k^{\text{over}}`$ on $`[1, \frac{6}{5}]`$ and $`[\frac{6}{5}, \frac{7}{5}]`$, exact golden-ratio block decomposition for $`N = 2`$ on $`[\frac{37}{25}, \frac{1+\sqrt{5}}{2}]`$, and 4-cell split backward gradient bridges ($`k = 10 \to 45 \to 64`$) + uniform tail descent ($`k \ge 64`$) on $`[\frac{7}{5}, \frac{81}{50}] \supset [\frac{7}{5}, \frac{1+\sqrt{5}}{2}]`$. *(Note: An exploratory conic SDP search for a direct 7-feature affine in $`k`$ uniform tail descent at $`m \le 32`$ across $`[7/5, 81/50]`$, halves, and quarters returned infeasible everywhere, confirming why the 159 exact rational `LDL^T` bridges in `07`/`08` are retained intact.)*
6. **Independent sanity & fault-injection self-tests**: 350 exact sharpness trajectories, 2D non-monotonicity and ADMM non-domination counterexamples, 15 rational Huber + $`|z|`$ kink trajectories, and negative/asymmetric matrix rejection checks.

---

## Lean 4 formalization

Lean and Mathlib v4.28.0 compile both public theorems.
`DrsConjecture.conjecture_5_1` gives the last proximal objective bound for
every paper horizon `N ≥ 1`, every `0 < γL ≤ 2√2−1`, and every
`0 < λ ≤ (1+√5)/2` in a real Hilbert space.
`DrsConjecture.rppa_golden_ratio_bound` specializes to the zero smooth
summand and every positive proximal stepsize. [Public Lean statements](./lean/DrsConjecture/MainTheorem.lean)

The final point has zero-based orbit index `N-1`. The small-relaxation proof
joins an endpoint mesh, two middle bands, 2,978 prefix cells and 100 Bernstein
control matrices. The golden-ratio regime uses 159 finite bridge certificates
before the infinite tail. The analytic and certificate soundness lemmas use
the standard Lean axioms. Concrete integer and rational checks use
`native_decide`. [Build and axiom audit](./lean/README.md)

---

## Repository Structure

```text
drs-conjecture-5-1/
├── README.md                              # English overview & reproduction guide
├── README_zh.md                           # Chinese overview & reproduction guide
├── verify_all.py                          # One-command master verifier -> audit_summary.json
├── tiny_kernel.py                         # Zero-dependency standalone LDL^T micro-kernel (275 certs)
├── requirements.txt                       # Python >= 3.10 standard library only (zero external deps)
├── CITATION.cff                           # Citation metadata
├── LICENSE                                # MIT License
├── audit_summary.json                     # Deterministic machine-readable verification report
├── .github/workflows/verify.yml           # CI running tiny_kernel.py, verify_all.py & Lean 4 build
├── paper/
│   ├── drs_conjecture_5_1.pdf             # Compiled English technical report (arXiv-style PDF)
│   └── drs_conjecture_5_1.tex             # LaTeX source for the technical report
├── proof/
│   ├── 01_main_theorem_and_proof.md       # Unified mathematical statement, corollaries & proof
│   ├── 02_tightness_and_obstacles.md      # Sharpness constructions & structural Lyapunov obstacles
│   └── 03_literature_and_scope.md         # Dual numbering in arXiv:2509.06676v2, prior work & scope
├── verifier/
│   ├── pure_poly.py                       # Exact multivariate polynomial ring MVPoly over Fraction
│   ├── rational_core.py                   # Pure-stdlib Fraction trajectory model & pivoted LDL^T
│   ├── bernstein_core.py                  # Exact N=1, N=2 golden-ratio block & Bernstein LDL^T replay
│   ├── small_relaxation.py                # Regimes (0, 1/64], [1/64, 1/20], [1/20, 1/14], [1/14, 1/3]
│   ├── underrelaxed_mid_and_gap.py        # Regimes [1/3, 2/3], [2/3, 7/9], [7/9, 8/9], [8/9, 1]
│   ├── overrelaxed_and_corner.py          # Regimes [1, 6/5], [6/5, 7/5], [7/5, (1+sqrt(5))/2]
│   └── concrete_orbits.py                 # Sharpness fixtures, counterexamples & fault-injection tests
├── lean/
│   ├── README.md                          # Lean 4 + Mathlib build guide & verbatim axiom audit
│   ├── lean-toolchain                     # leanprover/lean4:v4.28.0
│   ├── lakefile.toml                      # Mathlib v4.28.0 dependency
│   ├── lake-manifest.json                 # Locked Mathlib commit manifest
│   ├── DrsConjecture.lean                 # Root library import (exports conjecture_5_1 & RPPA)
│   ├── DrsConjecture/                     # Full Lean 4 + Mathlib proof (991 .lean files, 0 sorry)
│   └── tools/                             # Exact JSON-to-Lean exporters & sharded build runner
└── certificates/                          # 8 zero-redundancy exact rational JSON bundles
    ├── 01_interval_1_3_to_2_3.json
    ├── 02_interval_2_3_to_7_9.json
    ├── 03_interval_7_9_to_1_prefix.json
    ├── 04_interval_7_9_to_1_tail.json
    ├── 05_interval_1_to_6_5.json
    ├── 06_interval_6_5_to_7_5.json
    ├── 07_interval_7_5_to_phi_base.json
    └── 08_interval_7_5_to_phi_split.json
```

---

## Methodology, AI-Assistance Disclosure & Citation

- **Exactness (Zero Solver / Zero Float Trust)**: Numerical SDP solvers were used exclusively during heuristic discovery to suggest candidate Lyapunov templates and sparse multiplier patterns. The final repository neither imports nor depends on any numerical solver or floating-point tolerance; every proof step is verified algebraically over $`\mathbb{Q}`$ (and $`\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})`$ at the irrational endpoints) via deterministic pure-stdlib exact arithmetic and Lean 4.
- **Authorship & AI-Assistance Disclosure**: In line with emerging mathematical community standards (including the *Leiden Declaration on Artificial Intelligence and Mathematics*), the human author retains sole authorship and full responsibility for the mathematical statements, literature alignment, verification architecture, and correctness of this work. Generative AI tools were used as research and engineering assistants for proof exploration, Lyapunov ansatz iteration, rational rounding scripts, documentation drafting, and Lean 4 formalization engineering. **No step of the proof relies on trusting unverified AI reasoning**: correctness is independently checkable from scratch by running `tiny_kernel.py`, `verify_all.py`, and `lake build DrsConjecture`.
- **Concurrent Independent Work**: An independent resolution of Conjecture 5.1 was archived on Zenodo by YiFan Wang on `2026-11-28 17:10 UTC` ([`10.5281/zenodo.24632906`](https://doi.org/10.5281/zenodo.24632906), [GitHub](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds)), approximately one day before our initial `v1.0.0` Zenodo archive (`2026-11-29 17:41 UTC`). The two efforts are independent and complementary: Wang (2026) proves Conjecture 5.1 in finite dimensions via analytic arguments and 46 rational tensor Bernstein certificates and gives counterexamples (with Lean 4 files) to Conjectures 5.6 and 5.7, while this repository proves Conjecture 5.1 and its golden-ratio RPPA corollary over arbitrary real inner product spaces via a four-engine Lyapunov architecture, a single-file `LDL^T` micro-kernel, and a complete Lean 4 + Mathlib formalization (`v2.0.0`, `2026-11-30 00:17 UTC`). See [`proof/03_literature_and_scope.md`](./proof/03_literature_and_scope.md) for details.
- **Citation & Archiving**: Machine-readable citation metadata is provided in [`CITATION.cff`](./CITATION.cff). Permanent Zenodo archival DOIs:
  - Concept DOI (always resolves to the latest release): [`10.5281/zenodo.24658664`](https://doi.org/10.5281/zenodo.24658664)
  - `v2.0.0` (full Lean 4 + Mathlib proof, `2026-11-30 00:17 UTC`): [`10.5281/zenodo.24666339`](https://doi.org/10.5281/zenodo.24666339)
  - `v1.0.0` (initial exact rational release + Lean core, `2026-11-29 17:41 UTC`): [`10.5281/zenodo.24658665`](https://doi.org/10.5281/zenodo.24658665)

```bibtex
@software{chen2026drs,
  author       = {Chen, Keyu},
  title        = {{Exact Non-Ergodic Convergence Rate of Relaxed Douglas--Rachford Splitting: A Computer-Assisted Proof of Abbaszadehpeivasti--Zamani Conjecture 5.1}},
  year         = {2026},
  month        = nov,
  version      = {v2.0.1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24658664},
  url          = {https://doi.org/10.5281/zenodo.24658664}
}
```

- **Peer-Review Status**: Reproducible computer-assisted proof audited locally and via CI; formal external peer review remains subject to independent community scrutiny.
- **Contact**: For mathematical questions, verification reports, or academic correspondence, please open a [GitHub Issue](https://github.com/ky-chen23/drs-conjecture-5-1/issues) or reach out via [`@ky-chen23`](https://github.com/ky-chen23).
