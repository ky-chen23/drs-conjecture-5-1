# Literature Context, Dual Conjecture Numbering, and Verification Scope

## 1. Exact Location and Dual Numbering in Abbaszadehpeivasti & Zamani (2025)

In Hadi Abbaszadehpeivasti and Moslem Zamani, *"On the convergence rate of the Douglas-Rachford splitting algorithm"*, [arXiv:2509.06676v2](https://arxiv.org/abs/2509.06676v2) (posted September 13, 2025), the conjecture resolved in this package appears in **Section 5 (*Smooth convex optimization problems*)** under two numbering conventions depending on format:

- **arXiv HTML version** (`https://arxiv.org/html/2509.06676v2#S5`, numbered per section): **Conjecture 5.1**;
- **Official arXiv PDF version** (`https://arxiv.org/pdf/2509.06676v2`, page 11, numbered sequentially across the paper): **Conjecture 2**.

For unambiguous cross-referencing across all four conjectures in `arXiv:2509.06676v2`:

| PDF Number | HTML Number | Problem Setting & Algorithm | Status |
| :--- | :--- | :--- | :--- |
| **Conjecture 1** (p. 7) | Conjecture 3.5 | $`A=\partial g`$, $`B`$ cocoercive, fixed-point residual $`\Vert Tx^N - x^N\Vert^2`$ | **Outside our scope** (counterexample reported for residual rate in external unrefereed notes) |
| **Conjecture 2** (p. 11) | **Conjecture 5.1** | **Composite convex $`\min f(x) + g(x)`$ ($`f`$ convex $`L`$-smooth, $`g`$ proper closed convex), constant-relaxation DRS objective rate $`F(y_N) - F(s)`$** | **Proved here across the full closed upper rectangle $`(0, 2\sqrt{2}-1] \times (0, \frac{1+\sqrt{5}}{2}]`$** |
| **Conjecture 3** (p. 15) | Conjecture 5.6 | Composite convex DRS with time-varying Silver relaxation schedule $`\lambda_k`$ | **Outside our scope** (Wang reports a counterexample, see §3) |
| **Conjecture 4** (p. 16) | Conjecture 5.7 | Momentum-accelerated DRS (Algorithm 3) achieving $`O(1/N^2)`$ | **Outside our scope** (Wang reports a counterexample, see §3) |

Section 4 establishes linear convergence of distance to the fixed-point set under an error-bound condition (Theorem 4.2). Section 5 states the last-iterate composite objective-gap conjecture studied here. [Original paper, Sections 4 and 5](https://arxiv.org/html/2509.06676v2)

---

## 2. Comparison with Related Literature

| Reference | Algorithm & Assumptions | Dimension | Parameter Regime | Rate / Result | Relation to Theorem 1.1 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Gu & Yang (2020)** | Proximal point for maximal monotone inclusion | General monotone operators | Standard proximal point | Tight sublinear convergence analysis | The performance criterion is the inclusion residual. [Paper](https://doi.org/10.1137/19M1299049) |
| **Taylor & Drori (2023)** | First-order gradient methods | Smooth strongly convex functions | Condition-number dependent | Optimal worst-case distance to the solution | Provides a comparison for performance estimation. [Paper](https://arxiv.org/abs/2101.09741) |
| **Wang, Ma, Yang & Zhou (2024)**, `arXiv:2410.08890` | Relaxed PPA ($`f \equiv 0`$) | Arbitrary $`\mathbb{R}^d`$ | $`0 \lt \lambda \le \sqrt{2}`$ | Exact $`g(y_N) - g^\star \le \frac{\Vert w_1 - s\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | Corollary 1.3 ($`f \equiv 0`$) extends their general $`\mathbb{R}^d`$ objective theorem from $`\sqrt{2}`$ to $`\varphi = \frac{1+\sqrt{5}}{2}`$ |
| **Davis & Yin (2016 / 2017)** | DRS / Three-operator splitting | Hilbert space $`\mathcal{H}`$ | $`\gamma L \lt 2`$ or ergodic / residual | Ergodic $`O(1/N)`$ or non-tight constants | Does not establish the sharp non-ergodic constant $`\frac{1}{4\gamma[1+(N-1)\lambda]}`$ or thresholds $`(r_*, \varphi)`$ |
| **Ryu, Taylor, Bergeling & Giselsson (2020)**, *SIOPT* 30(3) | Operator splitting PEP | Hilbert space $`\mathcal{H}`$ | Fixed-point residual / strongly monotone | Tight contraction / residual rates | Does not address smooth + nonsmooth last-iterate objective suboptimality |
| **Abbaszadehpeivasti & Zamani (2025)**, `arXiv:2509.06676v2` | Relaxed DRS | $`\mathbb{R}^d`$ | Smooth $`(0, r_*) \times (0, \varphi)`$ conjectured | Conjectured $`\frac{\Vert w_1 - w^\star\Vert^2}{4\gamma[1+(N-1)\lambda]}`$ | **Theorem 1.1 proves Conjecture 5.1 (PDF Conjecture 2) in full + both closed upper endpoints** |
| **Upadhyaya, Das Gupta, Taylor, Banert & Giselsson (2025)**, `arXiv:2506.24076` (`AutoLyap`) | Automated Lyapunov SDP search | $`\mathcal{H}`$ | Numerical SDP / user-chosen template | Software framework for numerical Lyapunov search | Numerical SDP tool; does not prove Conjecture 5.1 or construct exact rational multi-regime / star-startup / redistributed certificates |

---

Chikhi derives the sharp terminal objective gap for positive $`s`$-composable schedules, including a horizon-dependent constant relaxation. The RPPA appendix gives an interval of fixed relaxations simultaneously for every horizon from step three. [Chikhi](https://arxiv.org/abs/2609.13765v2) · [Wang, Ma, Yang and Zhou](https://doi.org/10.1287/ijoo.2025.0075)

## 3. Concurrent work and verification scope

YiFan Wang's independent finite-dimensional proof uses 46 rational tensor Bernstein certificates and gives counterexamples to the two schedule conjectures. The independent archive appeared on November 28, 2026. The first exact rational version of the present work was archived on November 29, followed by the Lean formalization on November 30. [Wang's archive](https://doi.org/10.5281/zenodo.24632906) · [First rational release](https://doi.org/10.5281/zenodo.24658665) · [Lean release](https://doi.org/10.5281/zenodo.24666339)

Here the inner-product argument uses finite Gram forms over arbitrary real Hilbert spaces. The three relaxation intervals use analytic weighted rows on the first and 8 and 7 matrix certificates on the others. Two standard-library Python implementations replay the exact matrix identities. Floating-point SDP was used for discovery. Lean checks the full theorem and its RPPA corollary, including the standard Mathlib interface and both endpoint counterexamples. The 17 native checks consist of 15 matrix certificates and two prefix polynomials. The appendix's extension for pure RPPA at horizons at least three has its own direct proof and exact Python replay. [Axiom audit](../lean/DrsConjecture/CheckAxioms.lean) · [RPPA derivation](04_rppa_adjacent.md) · [Paper and AI disclosure](../paper/drs_conjecture_5_1.pdf)
