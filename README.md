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
0 \lt \gamma L \le 2\sqrt{2} - 1, \qquad 0 \lt \lambda \le \frac{1 + \sqrt{5}}{2},
```

and for **every integer $`N \ge 1`$**,

```math
F(y_N) - F(s) \le \frac{\|w_1 - s - \gamma\nabla f(s)\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

- **Global sharpness**: Attained with exact equality at every $`(\gamma, L, \lambda, N)`$ in 1D by $`f \equiv 0`$, $`g(z) = \frac{R}{2\gamma[1 + (N-1)\lambda]}|z|`$, $`w_1 = R`$, $`s = 0`$.
- **Sharp boundary thresholds**: For $`\gamma L > 2\sqrt{2} - 1`$, a 2D quadratic-plus-subspace problem violates the bound already at $`N = 1`$; for $`\lambda > \frac{1 + \sqrt{5}}{2}`$, a 1D nonsmooth reflection problem violates the bound at $`N = 2`$ even when $`f \equiv 0`$.
- **Immediate corollary for Relaxed Proximal Point Algorithm (RPPA)**: Setting $`f \equiv 0`$ (which is $`L`$-smooth for every $`L > 0`$) establishes the exact last-iterate objective bound $`g(y_N) - g(s) \le \frac{\Vert w_1 - s\Vert^2}{4\gamma[1 + (N-1)\lambda]}`$ for **all** $`\gamma > 0`$, **all** $`0 \lt \lambda \le \frac{1 + \sqrt{5}}{2}`$, and **all** $`N \ge 1`$ in any real Hilbert space, extending Wang–Ma–Yang–Zhou (2024, `arXiv:2410.08890`, $`\lambda \le \sqrt{2}`$) up to the sharp golden-ratio limit.

---

## The v3 proof

| Range | Argument | Matrix certificates |
|---|---|---:|
| $`N=1`$, any positive relaxation | Explicit identity and a planar obstruction at $`2\sqrt2-1`$ | 0 |
| $`N=2`$, $`(0,\varphi]`$ | The square and the one-dimensional counterexample share $`1+\lambda-\lambda^2`$ | 0 |
| $`(0,1/3]`$ | Six prefix signs on one cube, four star-startup polynomials and shifted descent | 0 |
| $`[1/3,1]`$ | Direct bounds at $`N=3,\ldots,7`$ and redistributed $`W_k`$ from step eight | 8 |
| $`[1,\varphi]`$ | Direct bounds at $`N=3,\ldots,6`$ and $`x_{k+1}`$-anchored $`V_k`$ from step seven | 7 |

All five cases are formally verified in Lean 4, and each Lyapunov potential requires only startup, descent, and terminal inequalities—with zero finite bridge certificates. Appendix A provides an independent, certificate-free proof for pure RPPA via a tridiagonal inverse and scalar concavity, establishing $`13/8\le\Lambda_{\ge3}\le(3+\sqrt{17})/4`$ for the common relaxation threshold on horizons $`N\ge3`$ ([appendix derivation](proof/04_rppa_adjacent.md)).

## Reproduce the verification

Run these three Python standard-library commands from the repository root:

```bash
python -B tiny_kernel.py
python -B verify_all.py
python -B -m verifier.rppa_adjacent
```

The self-contained 429-line kernel replays all 15 certificates and 64 PSD matrices from two JSON bundles totaling 127,625 bytes (about 128 KB). In the reference run, the kernel finishes in roughly 7–9 seconds, and the full verifier finishes in about 9 seconds while writing the [audit summary](audit_summary.json); the third command independently checks the algebra of Appendix A.

```bash
cd lean
lake exe cache get
python tools/build_shards.py
lake --wfail build DrsConjecture
lake env lean -DwarningAsError=true DrsConjecture/CheckAxioms.lean
```

Built against Lean/Mathlib v4.28.0, the library entry reaches 75 modules (76 Lean files totaling 1,004,292 bytes, or 1.00 MB, including the standalone axiom audit). Only 17 `native_decide` sites remain—15 for the matrix certificates and 2 for the prefix polynomials—cutting total source size by roughly 95% and native checks by 98.7% relative to the earlier 991-file / 20.04 MB / 1,291-site development. With Mathlib cached, a cold build of the three-interval proof library took 14.5 minutes with a 4.48 GiB peak memory footprint, while adding the variational bridge and counterexamples took 37 seconds incrementally.

The Mathlib interface accepts standard convexity, Lipschitz-gradient, and variational proximal hypotheses. All bridge lemmas, the pointwise equality construction, and both threshold counterexamples rely solely on the three standard axioms, whereas the assembled objective theorem additionally inherits the reflection axioms of its data checks ([MathlibBridge.lean](lean/DrsConjecture/MathlibBridge.lean) · [Sharpness.lean](lean/DrsConjecture/Sharpness.lean) · [Lean audit](lean/PROGRESS.md)).

## Repository layout

```text
paper/          drs_conjecture_5_1.tex, drs_conjecture_5_1.pdf
proof/          01–05, 07, 09–12
certificates/   01_underrelaxed_1_3_to_1.json, 02_overrelaxed_1_to_phi.json
verifier/       exact replay and Appendix A checks
lean/           DrsConjecture.lean, DrsConjecture/, tools/
tiny_kernel.py
verify_all.py
audit_summary.json
```

## Methodology, AI-Assistance Disclosure & Citation

- **Exactness (Zero Solver / Zero Float Trust)**: Numerical SDP solvers were used exclusively during heuristic discovery to suggest candidate Lyapunov templates and sparse multiplier patterns. The final repository neither imports nor depends on any numerical solver or floating-point tolerance; every proof step is verified algebraically over $`\mathbb{Q}`$ (and $`\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})`$ at the irrational endpoints) via deterministic pure-stdlib exact arithmetic and Lean 4.
- **Authorship & AI-Assistance Disclosure**: In line with emerging mathematical community standards (including the *Leiden Declaration on Artificial Intelligence and Mathematics*), the human author retains sole authorship and full responsibility for the mathematical statements, literature alignment, verification architecture, and correctness of this work. Generative AI tools were used as research and engineering assistants for proof exploration, Lyapunov ansatz iteration, rational rounding scripts, documentation drafting, and Lean 4 formalization engineering. **No step of the proof relies on trusting unverified AI reasoning**: correctness is independently checkable from scratch by running `tiny_kernel.py`, `verify_all.py`, and `lake build DrsConjecture`.
- **Concurrent Independent Work**: An independent resolution of Conjecture 5.1 was archived on Zenodo by YiFan Wang on `2026-11-28 17:10 UTC` ([`10.5281/zenodo.24632906`](https://doi.org/10.5281/zenodo.24632906), [GitHub](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds)), approximately one day before our initial `v1.0.0` Zenodo archive (`2026-11-29 17:41 UTC`). The two efforts are independent and complementary: Wang (2026) proves Conjecture 5.1 in finite dimensions via analytic arguments and 46 rational tensor Bernstein certificates and gives counterexamples (with Lean 4 files) to Conjectures 5.6 and 5.7, while this repository proves Conjecture 5.1 and its golden-ratio RPPA corollary over arbitrary real inner product spaces with the three-interval proof documented above. See [`proof/03_literature_and_scope.md`](./proof/03_literature_and_scope.md) for details.
- **Citation & Archiving**: Machine-readable citation metadata is provided in [`CITATION.cff`](./CITATION.cff). Permanent Zenodo archival DOIs:
  - Concept DOI (always resolves to the latest release): [`10.5281/zenodo.24658664`](https://doi.org/10.5281/zenodo.24658664)
  - `v3.0.0` (three-interval proof, 15 certificates, 75 Lean modules, `2026-12-03 05:02 UTC`): [`10.5281/zenodo.24769752`](https://doi.org/10.5281/zenodo.24769752)
  - `v2.0.0` (full Lean 4 + Mathlib proof, `2026-11-30 00:17 UTC`): [`10.5281/zenodo.24666339`](https://doi.org/10.5281/zenodo.24666339)
  - `v1.0.0` (initial exact rational release + Lean core, `2026-11-29 17:41 UTC`): [`10.5281/zenodo.24658665`](https://doi.org/10.5281/zenodo.24658665)

The following entry cites the v3.0.0 release via the concept DOI:

```bibtex
@software{chen2026drs,
  author       = {Chen, Keyu},
  title        = {{Exact Non-Ergodic Convergence Rate of Relaxed Douglas--Rachford Splitting: A Computer-Assisted Proof of Abbaszadehpeivasti--Zamani Conjecture 5.1}},
  year         = {2026},
  month        = dec,
  version      = {v3.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24658664},
  url          = {https://doi.org/10.5281/zenodo.24658664}
}
```

- **Peer-Review Status**: Reproducible computer-assisted proof audited locally and via CI; formal external peer review remains subject to independent community scrutiny.
- **Contact**: For mathematical questions, verification reports, or academic correspondence, please open a [GitHub Issue](https://github.com/ky-chen23/drs-conjecture-5-1/issues) or reach out via [`@ky-chen23`](https://github.com/ky-chen23).
