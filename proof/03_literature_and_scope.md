# Literature Context, Dual Conjecture Numbering, and Verification Scope

## 1. Exact Location and Dual Numbering in Abbaszadehpeivasti & Zamani (2025)

In Hadi Abbaszadehpeivasti and Moslem Zamani, *"On the convergence rate of the Douglas-Rachford splitting algorithm"*, [arXiv:2509.06676v2](https://arxiv.org/abs/2509.06676v2) (posted September 13, 2025), the conjecture resolved in this package appears in **Section 5 (*Smooth convex optimization problems*)** under two numbering conventions depending on format:

- **arXiv HTML version** (`https://arxiv.org/html/2509.06676v2#S5`, numbered per section): **Conjecture 5.1**;
- **Official arXiv PDF version** (`https://arxiv.org/pdf/2509.06676v2`, page 11, numbered sequentially across the paper): **Conjecture 2**.

For unambiguous cross-referencing across all four conjectures in `arXiv:2509.06676v2`:

| PDF Number | HTML Number | Problem Setting & Algorithm | Status |
| :--- | :--- | :--- | :--- |
| **Conjecture 1** (p. 7) | Conjecture 3.5 | General maximal monotone operators ($`A`$ cocoercive), fixed-point residual $`\Vert Tx^N - x^N\Vert^2`$ | **Outside our scope** (counterexample reported for residual rate in external unrefereed notes) |
| **Conjecture 2** (p. 11) | **Conjecture 5.1** | **Composite convex $`\min f(x) + g(x)`$ ($`f`$ convex $`L`$-smooth, $`g`$ proper closed convex), constant-relaxation DRS objective rate $`F(y_N) - F(s)`$** | **Proved here across the full closed upper rectangle $`(0, 2\sqrt{2}-1] \times (0, \frac{1+\sqrt{5}}{2}]`$** |
| **Conjecture 3** (p. 15) | Conjecture 6.1 | Nonsmooth DRS with time-varying Silver relaxation schedule $`\lambda_k`$ | **Outside our scope** (time-varying schedule) |
| **Conjecture 4** (p. 16) | Conjecture 6.2 | Momentum-accelerated DRS (Algorithm 3) achieving $`O(1/N^2)`$ | **Outside our scope** (accelerated three-sequence variant) |

Section 4 establishes linear convergence of distance to the fixed-point set under an error-bound condition (Theorem 4.2). Section 5 states the last-iterate composite objective-gap conjecture studied here. [Original paper, Sections 4 and 5](https://arxiv.org/html/2509.06676v2)

---

## 2. Comparison with Related Literature

| Reference | Algorithm & Assumptions | Dimension | Parameter Regime | Rate / Result | Relation to Theorem 1.1 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Gu & Yang (2020)** | Proximal point for maximal monotone inclusion | General monotone operators | Standard proximal point | Tight sublinear convergence analysis | The performance criterion is the inclusion residual. [Paper](https://doi.org/10.1137/19M1299049) |
| **Taylor & Drori (2023)** | First-order gradient methods | Smooth strongly convex functions | Condition-number dependent | Optimal worst-case distance to the solution | Provides a comparison for performance estimation. [Paper](https://arxiv.org/abs/2101.09741) |
| **Wang, Ma, Yang & Zhou (2024)**, `arXiv:2410.08890` | Relaxed PPA ($`f \equiv 0`$) | Arbitrary $`\mathbb{R}^d`$ | $`0 < \lambda \le \sqrt{2}`$ | Exact $`g(y_N) - g^\star \le \frac{\Vert w_1 - s\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | Corollary 1.3 ($`f \equiv 0`$) extends their general $`\mathbb{R}^d`$ objective theorem from $`\sqrt{2}`$ to $`\varphi = \frac{1+\sqrt{5}}{2}`$ |
| **Davis & Yin (2016 / 2017)** | DRS / Three-operator splitting | Hilbert space $`\mathcal{H}`$ | $`\gamma L < 2`$ or ergodic / residual | Ergodic $`O(1/N)`$ or non-tight constants | Does not establish the sharp non-ergodic constant $`\frac{1}{4\gamma[1+(N-1)\lambda]}`$ or thresholds $`(r_*, \varphi)`$ |
| **Ryu, Taylor, Bergeling & Giselsson (2020)**, *SIOPT* 30(3) | Operator splitting PEP | Hilbert space $`\mathcal{H}`$ | Fixed-point residual / strongly monotone | Tight contraction / residual rates | Does not address smooth + nonsmooth last-iterate objective suboptimality |
| **Abbaszadehpeivasti & Zamani (2025)**, `arXiv:2509.06676v2` | Relaxed DRS | $`\mathbb{R}^d`$ | Smooth $`(0, r_*) \times (0, \varphi)`$ conjectured | Conjectured $`\frac{\Vert w_1 - w^\star\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | **Theorem 1.1 proves Conjecture 5.1 (PDF Conjecture 2) in full + both closed upper endpoints** |
| **Upadhyaya, Das Gupta, Taylor, Banert & Giselsson (2025)**, `arXiv:2506.24076` (`AutoLyap`) | Automated Lyapunov SDP search | $`\mathcal{H}`$ | Numerical SDP / user-chosen template | Software framework for numerical Lyapunov search | Numerical SDP tool; does not prove Conjecture 5.1 or construct exact rational multi-regime / star-startup / redistributed certificates |

---

## 3. Methodology and Verification Scope Statement

To maintain strict mathematical transparency, we distinguish three separate claims:

1. **Mathematical & Algorithmic Rigor (100% Exact, Zero Solver Tolerance)**:
   - Floating-point semidefinite programming (SDP) solvers were used **exclusively during heuristic exploration** to suggest candidate Lyapunov coefficients and multiplier sparsity patterns.
   - **No floating-point solver output is trusted in the proof.** Every certificate stored in [`certificates/`](../certificates/) consists of exact rational numbers (`"p/q"` strings), every verification step in [`verifier/`](../verifier/) and [`tiny_kernel.py`](../tiny_kernel.py) uses **zero external dependencies** (Python standard library `fractions.Fraction` + exact multivariate polynomial arithmetic `MVPoly`), and the dimension-free core theorems are formally verified in Lean 4 + Mathlib under [`lean/`](../lean/README.md):
     - Nonnegativity of convex/cocoercive interpolation multipliers $`\mu_r \ge 0`$ (or exact Bernstein control coefficients on $`\lambda`$-intervals);
     - Exact zero polynomial identity for function-value balance and quadratic matrix residuals across all monomials $`t^a s^b`$;
     - Unified exact positive semidefiniteness via rational pivoted $`P M P^\top = L D L^\top`$ factorization with exact entrywise reconstruction across all certificate matrices and Bernstein star-startup control matrices;
     - Exact outward-rounded rational bounds (`upper`, `upper_sqrt` verified via `res * res >= x`) on small-relaxation sums.

2. **Contemporaneous results and scope (November 2026)**
   - **Concurrent independent Zenodo archive on Conjecture 5.1**: On `2026-11-28 17:10 UTC` (prior to our initial `v1.0.0` Zenodo archive on `2026-11-29 17:41 UTC`, [`10.5281/zenodo.24658665`](https://doi.org/10.5281/zenodo.24658665)), YiFan Wang independently archived a computer-assisted resolution of Conjecture 5.1 at [Wang (2026), `10.5281/zenodo.24632906`](https://doi.org/10.5281/zenodo.24632906) ([GitHub repository](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds)). The two works were developed independently and are complementary in scope and methodology: Wang (2026) proves Conjecture 5.1 in finite dimensions via analytic arguments and 46 rational tensor Bernstein certificates and additionally provides counterexamples (with Lean 4 files) to Conjectures 5.6 and 5.7, whereas the present work proves Conjecture 5.1 and its golden-ratio RPPA corollary over arbitrary real inner product spaces via a four-engine Lyapunov and energy-envelope architecture, a single-file pure-stdlib `LDL^T` micro-kernel (`tiny_kernel.py`), and a complete Lean 4 + Mathlib formalization (`DrsConjecture.conjecture_5_1`, `DrsConjecture.rppa_golden_ratio_bound`, archived in `v2.0.0` on `2026-11-30 00:17 UTC`, [`10.5281/zenodo.24666339`](https://doi.org/10.5281/zenodo.24666339)).
   - Chikhi derives the exact final proximal objective gap for positive $`s`$-composable schedules and applies it to the original silver schedule. His constant-schedule result identifies a horizon-dependent relaxation optimizing the terminal residual. Our RPPA statement concerns the objective gap for each fixed relaxation up to the golden ratio. [Chikhi, arXiv:2609.13765v2](https://arxiv.org/abs/2609.13765v2)
   - Wang, Ma, Yang and Zhou give the tight constant-relaxation objective and subgradient bounds through $`\sqrt{2}`$ and analyze two families of variable relaxation schedules. [Wang et al., journal publication](https://doi.org/10.1287/ijoo.2025.0075)
   - The November 2026 counterexample report ([Evidence Press](https://evidencepress.org/releases/douglas-rachford-residual-counterexamples/) / [`10.5281/zenodo.23990902`](https://doi.org/10.5281/zenodo.23990902)) concerns Conjecture 3.5 (PDF Conjecture 1), the fixed-point residual under cocoercivity. Conjecture 5.1 measures the composite objective at the proximal output.

3. **AI-Assistance Disclosure & Peer-Review Caveat**:
   - Following mathematical community disclosure standards (including the *Leiden Declaration on Artificial Intelligence and Mathematics*), the human author holds sole authorship and full accountability for all claims and proofs. Generative AI tools assisted with proof exploration, Lyapunov template iteration, scripting, exposition, and Lean 4 formalization engineering; no step of the proof trusts unverified AI reasoning, as every claim is independently re-checked by the deterministic pure-stdlib exact rational kernel and Lean 4.
   - This repository presents a locally audited, reproducible, computer-assisted mathematical proof. Formal external peer review and absolute priority relative to unpublished or unindexed manuscripts remain subject to standard community verification.
