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

In `arXiv:2509.06676v2` itself, Theorem 4.1 (PDF Theorem 3, p. 8) proved the exact rate $`\frac{\Vert w_1 - w^\star\Vert^2}{4\gamma[1 + (N-1)\lambda]}`$ in the **nonsmooth** case ($`L = \infty`$ absent, i.e. both $`f, g`$ general proper closed convex) for pure under-relaxation $`\lambda \in (0, 1]`$ with constant $`2\gamma[1 + (N-1)\lambda]`$ in the denominator (twice as large as the smooth-plus-nonsmooth bound), and Section 5 verified Conjecture 5.1 numerically via PEP for small horizons while noting its analytic proof as an open problem.

---

## 2. Comparison with Related Literature

| Reference | Algorithm & Assumptions | Dimension | Parameter Regime | Rate / Result | Relation to Theorem 1.1 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Gu & Yang (2020)**, *SIAM J. Optim.* 30(3) | Relaxed PPA ($`f \equiv 0`$) | $`\dim\mathcal{H} = 1`$ (and $`\lambda \le \sqrt{2}`$ in $`\mathcal{H}`$ for subgradient norm) | $`0 < \lambda \le \frac{1+\sqrt{5}}{2}`$ (1D) | Tight residual/subgradient rate | Covers $`f \equiv 0`$ in 1D; left general-dimensional objective rate on $`(\sqrt{2}, \varphi]`$ open |
| **Taylor & Drori (2023)**, *Math. Program.* 199 | Relaxed PPA ($`f \equiv 0`$, $`g`$ smooth or nonsmooth) | $`\dim\mathcal{H} = 1`$ on $`(\sqrt{2}, \varphi]`$ | $`0 < \lambda \le \frac{1+\sqrt{5}}{2}`$ | Exact subgradient / objective PEP rates | Covers $`f \equiv 0`$; composite splitting $`f + g`$ with $`L`$-smooth $`f`$ not treated |
| **Wang, Ma, Yang & Zhou (2024)**, `arXiv:2410.08890` | Relaxed PPA ($`f \equiv 0`$) | Arbitrary $`\mathbb{R}^d`$ | $`0 < \lambda \le \sqrt{2}`$ | Exact $`g(y_N) - g^\star \le \frac{\Vert w_1 - s\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | Corollary 1.3 ($`f \equiv 0`$) extends their general $`\mathbb{R}^d`$ objective theorem from $`\sqrt{2}`$ to $`\varphi = \frac{1+\sqrt{5}}{2}`$ |
| **Davis & Yin (2016 / 2017)** | DRS / Three-operator splitting | Hilbert space $`\mathcal{H}`$ | $`\gamma L < 2`$ or ergodic / residual | Ergodic $`O(1/N)`$ or non-tight constants | Does not establish the sharp non-ergodic constant $`\frac{1}{4\gamma[1+(N-1)\lambda]}`$ or thresholds $`(r_*, \varphi)`$ |
| **Ryu, Taylor, Bergeling & Giselsson (2020)**, *SIOPT* 30(3) | Operator splitting PEP | Hilbert space $`\mathcal{H}`$ | Fixed-point residual / strongly monotone | Tight contraction / residual rates | Does not address smooth + nonsmooth last-iterate objective suboptimality |
| **Abbaszadehpeivasti & Zamani (2025)**, `arXiv:2509.06676v2` | Relaxed DRS | $`\mathbb{R}^d`$ | Nonsmooth $`\lambda \in (0, 1]`$ proved; smooth $`(0, r_*) \times (0, \varphi)`$ conjectured | Conjectured $`\frac{\Vert w_1 - w^\star\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | **Theorem 1.1 proves Conjecture 5.1 (PDF Conjecture 2) in full + both closed upper endpoints** |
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

2. **Literature Check Status (Targeted Audit as of November 2026)**:
   - Direct inspection of `arXiv:2509.06676` confirms `v2` (September 13, 2025) as the latest posted version and verifies that Conjecture 5.1 (PDF Conjecture 2) is open therein.
   - Forward-citation and adjacent-keyword checks across Google Scholar, Semantic Scholar, OpenAlex, and arXiv identified no prior or concurrent preprint proving or refuting Conjecture 5.1 (PDF Conjecture 2), nor proving the general-dimensional RPPA objective rate on $`(\sqrt{2}, \varphi]`$.

3. **AI-Assistance Disclosure & Peer-Review Caveat**:
   - Following mathematical community disclosure standards (including the *Leiden Declaration on Artificial Intelligence and Mathematics*), the human author holds sole authorship and full accountability for all claims and proofs. Generative AI tools assisted with proof exploration, Lyapunov template iteration, scripting, exposition, and Lean 4 formalization engineering; no step of the proof trusts unverified AI reasoning, as every claim is independently re-checked by the deterministic pure-stdlib exact rational kernel and Lean 4.
   - This repository presents a locally audited, reproducible, computer-assisted mathematical proof. Formal external peer review and absolute priority relative to unpublished or unindexed manuscripts remain subject to standard community verification.
