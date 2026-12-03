# Exact Non-Ergodic Convergence Rate of Relaxed Douglas–Rachford Splitting: Main Theorem and Unified Proof

## 1. Problem Setup, Main Theorem, and Direct Corollaries

Let $`\mathcal{H}`$ be a real Hilbert space (in particular $`\mathcal{H} = \mathbb{R}^d`$ for any finite dimension $`d \ge 1`$) with inner product $`\langle \cdot, \cdot \rangle`$ and induced norm $`\Vert \cdot\Vert`$. Consider the composite convex optimization problem

```math
\min_{x \in \mathcal{H}} \; F(x) := f(x) + g(x),
```

under the following standard assumptions:

1. $`f : \mathcal{H} \to \mathbb{R}`$ is convex and $`L`$-smooth ($`L > 0`$), i.e., differentiable everywhere with $`\Vert \nabla f(x) - \nabla f(y)\Vert  \le L\Vert x - y\Vert`$ for all $`x, y \in \mathcal{H}`$;
2. $`g : \mathcal{H} \to \mathbb{R} \cup \lbrace +\infty\rbrace`$ is proper, lower semicontinuous (closed), and convex;
3. $`\arg\min_{x \in \mathcal{H}} F(x) \neq \emptyset`$. Fix any minimizer $`s \in \arg\min F`$; by first-order optimality, $`-\nabla f(s) \in \partial g(s)`$, and $`w^\star := s + \gamma \nabla f(s)`$ is a fixed point of the Douglas–Rachford operator for every stepsize $`\gamma > 0`$.

Given an arbitrary initial governing point $`w_1 \in \mathcal{H}`$, stepsize $`\gamma > 0`$, and relaxation parameter $`\lambda > 0`$, the **first $`f`$, then $`g`$** relaxed Douglas–Rachford splitting (DRS) iteration generates $`(x_k, y_k, w_{k+1})_{k \ge 1}`$ via

```math
\begin{aligned}
x_k &= \mathrm{prox}_{\gamma f}(w_k), \\
y_k &= \mathrm{prox}_{\gamma g}(2x_k - w_k), \\
w_{k+1} &= w_k + \lambda(y_k - x_k).
\end{aligned}
```

In Section 5 of *"On the convergence rate of the Douglas-Rachford splitting algorithm"* ([arXiv:2509.06676v2](https://arxiv.org/abs/2509.06676v2); **Conjecture 5.1** in the arXiv HTML version, **Conjecture 2** in the PDF version), Hadi Abbaszadehpeivasti and Moslem Zamani conjectured the exact non-ergodic (last-iterate) objective suboptimality bound on the open parameter rectangle $`0 \lt \gamma L \lt 2\sqrt{2}-1`$, $`0 \lt \lambda \lt \frac{1+\sqrt{5}}{2}`$. We prove that this exact bound holds across the **entire half-closed parameter rectangle**, including both irrational upper endpoints.

### Theorem 1.1 (Exact Last-Iterate Rate of Relaxed DRS)

Let $`f`$ be convex and $`L`$-smooth ($`L > 0`$), $`g`$ be proper, closed, and convex on $`\mathcal{H}`$, and $`s \in \arg\min(f + g)`$. If

```math
0 \lt \gamma L \le r_* := 2\sqrt{2} - 1 \approx 1.828427, \qquad 0 \lt \lambda \le \varphi := \frac{1 + \sqrt{5}}{2} \approx 1.618034,
```

then for every initial point $`w_1 \in \mathcal{H}`$ and every integer $`N \ge 1`$,

```math
F(y_N) - F(s) \le \frac{\|w_1 - s - \gamma\nabla f(s)\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

Moreover, the bound is **globally tight**: for every $`(\gamma, L, \lambda, N)`$ in this domain and every $`R > 0`$, equality is attained already in one dimension ($`\mathcal{H} = \mathbb{R}`$) by $`f \equiv 0`$ and $`g(z) = \frac{R}{2\gamma[1 + (N-1)\lambda]}|z|`$ initialized at $`w_1 = R`$ (with $`s = 0`$ and $`w^\star = 0`$). Neither upper threshold $`r_* = 2\sqrt{2}-1`$ nor $`\varphi = \frac{1+\sqrt{5}}{2}`$ can be enlarged without increasing the worst-case constant (see [02_tightness_and_obstacles.md](./02_tightness_and_obstacles.md)).

---

### Direct Corollaries

#### Corollary 1.2 (Dimension-Free Validity in Arbitrary Real Hilbert Spaces)

Every step of the proof reduces an expression of the form

```math
\mathcal{T} := \|w_1 - w^\star\|^2 - 4\gamma\big[1 + (N-1)\lambda\big]\big[F(y_N) - F(s)\big]
\quad \text{(or an intermediate Lyapunov difference)}
```

to an exact conical combination of valid nonnegative scalar convex/cocoercive slacks $`\sum_\alpha \mu_\alpha \sigma_\alpha`$ ($`\mu_\alpha \ge 0,\; \sigma_\alpha \ge 0`$) plus a positive-semidefinite quadratic form $`\sum_{i,j=1}^m M_{ij}\langle u_i, u_j\rangle`$ ($`M \succeq 0`$) in finitely many Hilbert-space vectors $`u_1, \dots, u_m \in \mathcal{H}`$. Because the Gram matrix $`G_{ij} = \langle u_i, u_j\rangle_{\mathcal{H}}`$ of any finite tuple in any real Hilbert space $`\mathcal{H}`$ is symmetric positive semidefinite, $`\sum_{i,j} M_{ij}\langle u_i, u_j\rangle = \mathrm{tr}(M G) \ge 0`$ holds identically without any restriction on the dimension of $`\mathcal{H}`$.

#### Corollary 1.3 (Exact Last-Iterate Rate of Constant-Relaxation Proximal Point Algorithm up to $`\varphi`$)

Take $`f \equiv 0`$. Then $`f`$ is convex and $`L`$-smooth for every $`L > 0`$, so choosing $`L = r_*/\gamma`$ satisfies $`\gamma L \le r_*`$ for **every** stepsize $`\gamma > 0`$. Since $`\mathrm{prox}_{\gamma f} = \mathrm{Id}`$, the iteration reduces to the constant-relaxation Proximal Point Algorithm (RPPA)

```math
y_k = \mathrm{prox}_{\gamma g}(w_k), \qquad w_{k+1} = (1 - \lambda)w_k + \lambda y_k.
```

Theorem 1.1 immediately yields, for **every** $`\gamma > 0`$, **every** $`0 \lt \lambda \le \frac{1+\sqrt{5}}{2}`$, **every** proper closed convex $`g : \mathcal{H} \to \mathbb{R} \cup \lbrace +\infty\rbrace`$, and **every** integer $`N \ge 1`$,

```math
g(y_N) - g(s) \le \frac{\|w_1 - s\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

In general dimension $`\dim\mathcal{H} \ge 2`$, this extends the previously established exact last-iterate objective bound of Wang, Ma, Yang, and Zhou (2024, `arXiv:2410.08890`, proven for $`\lambda \in (0, \sqrt{2}]`$) across the remaining interval $`(\sqrt{2}, \varphi]`$.

#### Corollary 1.4 (Stepsize Monotonicity via Rational Smoothness Caps)

If $`f`$ is convex and $`L`$-smooth with $`0 \lt \gamma L \le \rho`$, then $`f`$ is also $`(\rho/\gamma)`$-smooth. Consequently, establishing Theorem 1.1 at a rational smoothness parameter $`\rho \in \mathbb{Q}_{>0}`$ satisfying $`(1 + \rho)^2 > 8`$ (equivalently $`\rho > 2\sqrt{2}-1`$) proves the theorem simultaneously for **all** $`0 \lt \gamma L \le \rho`$, and in particular on the closed target interval $`(0, 2\sqrt{2}-1]`$. The three rational caps used in our multi-step proofs satisfy

```math
\left(1 + \frac{64}{35}\right)^2 - 8 = \frac{1}{1225} > 0, \qquad
\left(1 + \frac{11}{6}\right)^2 - 8 = \frac{1}{36} > 0, \qquad
\left(1 + \frac{373}{204}\right)^2 - 8 = \frac{1}{41616} > 0.
```

---

## 2. Normalization and Fundamental Operator Inequalities

Fix $`s \in \arg\min F`$ and $`a_\star := \nabla f(s) \in -\partial g(s)`$. Applying the tilt-and-shift gauge transformation

```math
\tilde{f}(z) := \gamma\Big[f(s + z) - f(s) - \langle a_\star, z\rangle\Big], \qquad
\tilde{g}(z) := \gamma\Big[g(s + z) - g(s) + \langle a_\star, z\rangle\Big],
```

reduces the problem without loss of generality to **unit-stepsize ($`\gamma = 1`$) canonical form** (note $`\tilde{f} + \tilde{g} = \gamma(F(s + \cdot) - F(s))`$ and $`\nabla\tilde{f}(z) = \gamma(\nabla f(s+z) - a_\star)`$):

- $`s = 0`$, $`w^\star = 0`$, $`R = \Vert w_1\Vert`$, $`\tilde{f}(0) = \tilde{g}(0) = 0`$, $`\nabla \tilde{f}(0) = 0 \in \partial \tilde{g}(0)`$, so $`\tilde{f}(z) \ge 0`$ and $`\tilde{g}(z) \ge 0`$ for all $`z`$;
- $`\tilde{f}`$ is convex and $`r`$-smooth with $`r := \gamma L`$;
- $`x_k = w_k - a_k`$ where $`a_k := \nabla \tilde{f}(x_k)`$, $`y_k = 2x_k - w_k - \xi_k`$ where $`\xi_k \in \partial \tilde{g}(y_k)`$, $`d_k := x_k - y_k = a_k + \xi_k`$ (so $`\xi_k = d_k - a_k`$), and $`w_{k+1} = w_k - \lambda d_k`$.

In this normalization (dropping tildes below), the target inequality at horizon $`N \ge 1`$ reads

```math
4 A_N \big[f(y_N) + g(y_N)\big] \le \|w_1\|^2, \qquad A_N := 1 + (N - 1)\lambda.
```

(In our certificate replay engine [`verifier/rational_core.py`](../verifier/rational_core.py), vectors are equivalently scaled to half-step coordinates $`\hat{\gamma} = 1/2`$, $`\hat{L} = 2r`$, eliminating fractions of $`1/2`$ in proximal updates; the two normalizations differ only by a fixed diagonal coordinate rescaling.)

Every certificate uses **only** the following exact inequalities valid for all sampled points $`(p, g_p, v_p)`$ of $`f`$ or $`g`$ (including the origin triple $`(p, g_p, v_p) = (0, 0, 0)`$):

1. **Cocoercive smooth interpolation** for $`f`$ ($`r`$-smooth convex): for any pair of points $`p, q`$ with $`a_p = \nabla f(p)`$, $`a_q = \nabla f(q)`$,

```math
\mathcal{I}_f(p, q) := f(q) - f(p) - \langle a_q, q - p\rangle + \frac{1}{2r}\|a_p - a_q\|^2 \le 0, \qquad \text{i.e.,} \quad -\mathcal{I}_f(p, q) \ge 0.
```

   Specializing to $`(p, q) = (0, x)`$ and $`(x, 0)`$ yields $`J(x) := \langle a_x, x\rangle - f(x) \ge \frac{1}{2r}\Vert a_x\Vert^2`$ and $`f(x) \ge \frac{1}{2r}\Vert a_x\Vert^2`$.
2. **Subgradient convex interpolation** for $`g`$: for any pair of points $`p, q`$ with $`\xi_q \in \partial g(q)`$,

```math
-\mathcal{I}_g(p, q) := g(p) - g(q) - \langle \xi_q, p - q\rangle \ge 0.
```

   Specializing to $`p = 0`$ yields $`I(y) := \langle \xi_y, y\rangle - g(y) \ge 0`$; when `include_g_minimum=True` ($`q = 0, \xi_0 = 0`$), it also includes $`g(p) \ge 0`$.

---

## 3. Horizon $`N = 1`$ Across All $`\lambda > 0`$ and $`0 \lt \gamma L \le 2\sqrt{2}-1`$

Because $`y_1 = \mathrm{prox}_{\gamma g}(2x_1 - w_1)`$ is computed **before** the relaxation update $`w_2 = w_1 + \lambda(y_1 - x_1)`$, the $`N = 1`$ bound is completely independent of $`\lambda`$. Rescaling gradients in unit $`L`$ coordinates ($`x_1 = w_1 - r a`$, $`y_1 = w_1 - 2r a - r b`$, $`c = \nabla f(y_1)`$), direct polynomial expansion (verified in exact `MVPoly` polynomial arithmetic in [`verifier/bernstein_core.py`](../verifier/bernstein_core.py), `verify_one_step_theorem`, and formally proved in Lean 4 as `DrsConjecture.drs_one_step_bound`) gives the **exact universal identity**

```math
\begin{aligned}
\frac{\|w_1\|^2}{4r} - \big[f(y_1) + g(y_1)\big]
&= \Big[\langle a, x_1\rangle - f(x_1) - \tfrac{1}{2}\|a\|^2\Big]
 + \frac{1}{2}\Big[f(x_1) - \tfrac{1}{2}\|a\|^2\Big]
 + \frac{1}{2}\Big[\langle c, y_1\rangle - f(y_1) - \tfrac{1}{2}\|c\|^2\Big] \\
&\quad + \frac{1}{2}\Big[f(x_1) - f(y_1) - \langle c, x_1 - y_1\rangle - \tfrac{1}{2}\|a - c\|^2\Big]
 + \Big[\langle b, y_1\rangle - g(y_1)\Big] \\
&\quad + \frac{1}{4r}\big\|w_1 - 2r(a + b) - r c\big\|^2
 + \left\|a + \frac{r - 1}{4}c\right\|^2
 + \frac{8 - (1 + r)^2}{16}\|c\|^2.
\end{aligned}
```

Every bracketed slack is nonnegative by cocoercivity of $`f`$ and convexity of $`g`$, and the final coefficient $`\frac{8 - (1+r)^2}{16}`$ is nonnegative if and only if $`0 \lt r \le 2\sqrt{2} - 1`$. Thus Theorem 1.1 holds for $`N = 1`$ across all $`\lambda > 0`$ and $`0 \lt \gamma L \le 2\sqrt{2}-1`$.

The second horizon admits a global decomposition. Three relaxation intervals cover all later horizons.

---

## 4. Global two-step identity and the small-relaxation interval

At $`N=2`$ the under-relaxed proof uses $`s=1/r_*`$ and the over-relaxed proof uses $`11/6`$. The factor $`D(\lambda)=1+\lambda-\lambda^2`$ multiplies an explicit square. On a one-dimensional two-slope function, the excess over the claimed bound is exactly $`-\lambda D(\lambda)`$. [Two-step decomposition](10_two_step_bound.md) · [Lean theorem](../lean/DrsConjecture/TwoStep.lean)

On $`(0,1/3]`$, set $`K=N-1`$, $`T=K\lambda`$ and use the energy

```math
E_i=\|w_i\|^2+2(i-1)\lambda [f(x_i)+g(y_i)]+(i-1)\lambda[(i-1)\lambda+2]\|d_i\|^2.
```

For $`N\lambda\le3`$, $`K\ge1`$, two discrete primitives evaluate the rows of the triangular energy form. Six tensor Bernstein signs on a single cube certify a positive weight vector and its three scaled row sums. At $`n=\lceil3/\lambda\rceil`$, two Schur eliminations reduce star startup to four scalar polynomial signs. Both arguments use the Hilbert-space weighted row-sum lemma. The shifted energy $`E_i-(i-2)\lambda\|a_i\|^2/\rho`$ then descends for $`i\lambda\ge3`$, giving all $`N\ge n`$. [Prefix rows](12_small_prefix_rows.md) · [Star startup and tail](09_small_relaxation.md) · [Lean assembly](../lean/DrsConjecture/SmallRelaxation.lean)

## 5. The two matrix-certified intervals

| Relaxation | Direct horizons | Startup, descent and terminal | Total |
|---|---|---|---:|
| $`[1/3,1]`$ | $`N=3,\ldots,7`$ | Redistributed potential $`W_k`$ from $`k=8`$, with $`\alpha=5/16`$ | 8 |
| $`[1,\varphi]`$ | $`N=3,\ldots,6`$ | Smooth-point-anchored $`V_k`$ from $`k=7`$ | 7 |

Each direct certificate eliminates the initial coordinate using its exact equality direction. All three tail inequalities operate on the entire corresponding interval at $`\rho=373/204`$. Chaining startup, $`N-m`$ descents and the terminal bound proves the result at every $`N\ge m`$, including startup itself. The only split between these two proofs is at one. A concave-determinant descent on $`[1/3,2/3]`$ remains available as an alternative. [Under-relaxation](11_underrelaxed_from_eight.md) · [Over-relaxation](07_unified_overrelaxation.md) · [Determinant proof](../lean/DrsConjecture/TailDeterminant.lean)

## 6. Verification and sharpness

The two JSON bundles contain 15 certificates and 64 PSD matrices. The independent standard-library kernel replays the matrix certificates. The master verifier also checks the analytic polynomials, parameter coverage and concrete orbits. The Lean library proves each of the five coverage cases, bridges the variational proximal assumptions to its orbit model, and constructs both threshold counterexamples. [Exact verifier](../verify_all.py) · [Independent kernel](../tiny_kernel.py) · [Mathlib interface](../lean/DrsConjecture/MathlibBridge.lean) · [Sharpness](02_tightness_and_obstacles.md)

For pure RPPA a direct proof by a tridiagonal inverse gives the all-horizon bound through $`\varphi`$ and the bound through $`13/8`$ when $`N\ge3`$. The three-step obstruction gives the upper endpoint estimate $`(3+\sqrt{17})/4`$. [Independent RPPA proof](04_rppa_adjacent.md)
