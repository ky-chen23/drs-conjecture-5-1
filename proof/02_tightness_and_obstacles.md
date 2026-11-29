# Tightness Constructions, Boundary Counterexamples, and Structural Lyapunov Obstacles

This document records the exact algebraic constructions establishing two facts:

1. **Optimality of every quantitative feature of Theorem 1.1** (the constant $`\frac{1}{4\gamma[1+(N-1)\lambda]}`$, the stepsize threshold $`r_* = 2\sqrt{2}-1`$, the relaxation threshold $`\varphi = \frac{1+\sqrt{5}}{2}`$, and the fixed-point initial distance $`\Vert w_1 - s - \gamma\nabla f(s)\Vert^2`$);
2. **Necessity of the multi-regime proof architecture** (non-monotonicity of $`F(y_k)`$, failure of conjugate-ADMM domination, early-step non-descent, Huber/$`\ell_1`$ kink-entry drift forcing function-value redistribution near $`\lambda = 1`$, and the 6th-iterate linear Huber startup cap forcing cell splitting near $`\lambda = \varphi`$).

All algebraic identities and concrete counterexamples below are verified automatically in [`verifier/bernstein_core.py`](../verifier/bernstein_core.py), [`verifier/underrelaxed_mid_and_gap.py`](../verifier/underrelaxed_mid_and_gap.py), [`verifier/overrelaxed_and_corner.py`](../verifier/overrelaxed_and_corner.py), and [`verifier/concrete_orbits.py`](../verifier/concrete_orbits.py).

---

## 1. Global Sharpness Across All $`(\gamma, L, \lambda, N)`$

Fix any $`\gamma > 0`$, $`L > 0`$, $`\lambda > 0`$, integer $`N \ge 1`$, and initial radius $`R > 0`$. On $`\mathcal{H} = \mathbb{R}`$, set

```math
f(z) \equiv 0, \qquad g(z) = \tau |z|, \qquad \tau := \frac{R}{2\gamma\big[1 + (N - 1)\lambda\big]}, \qquad w_1 := R.
```

Then $`f`$ is convex and $`L`$-smooth, $`s = 0`$ is the unique minimizer of $`F = f + g`$ with $`F(s) = 0`$ and $`w^\star = 0`$, so $`\Vert w_1 - w^\star\Vert^2 = R^2`$. For $`k = 1, \dots, N`$:

- $`x_k = w_k`$;
- $`2x_k - w_k = w_k > \gamma\tau`$ (since $`w_k = R - (k - 1)\lambda\gamma\tau = \gamma\tau[2 + (2N - k - 1)\lambda] > \gamma\tau`$), hence $`y_k = w_k - \gamma\tau > 0`$ and $`y_k - x_k = -\gamma\tau`$;
- $`w_{k+1} = w_k - \lambda\gamma\tau`$.

At step $`N`$, $`y_N = R - [1 + (N - 1)\lambda]\gamma\tau = \frac{R}{2}`$, giving exact equality:

```math
F(y_N) - F(s) = \tau y_N = \frac{R^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

---

## 2. Exact Stepsize Threshold $`\gamma L = 2\sqrt{2} - 1`$ (Why 1D Misses the True Limit)

In one dimension ($`\mathcal{H} = \mathbb{R}`$), $`N = 1`$ actually satisfies $`F(y_1) - F(s) \le \frac{\Vert w_1 - w^\star\Vert^2}{4\gamma}`$ all the way up to $`\gamma L \le 3`$. In dimension $`d \ge 2`$, however, rotational coupling between $`\mathrm{prox}_{\gamma f}`$ and $`\mathrm{prox}_{\gamma g}`$ breaks the $`\frac{1}{4\gamma}`$ constant strictly above $`r_* = 2\sqrt{2} - 1`$.

Specifically, on $`\mathbb{R}^2`$, let $`f(z_1, z_2) = \frac{L}{2}z_1^2`$ and $`g = \iota_S`$ be the indicator of a 1D subspace $`S = \mathrm{span}\lbrace (\sqrt{q}, \sqrt{1-q})\rbrace`$ with $`q \in (0, 1)`$, so $`s = (0, 0)`$ and $`w^\star = (0, 0)`$. Setting $`r = \gamma L`$ and $`t = \frac{1 - r}{1 + r}`$, the worst-case ratio at $`N = 1`$ over initial points $`w_1 \neq 0`$ equals

```math
\sup_{w_1 \neq 0} \frac{4\gamma\big[F(y_1) - F(0)\big]}{\|w_1\|^2} = 2 r q\big(1 - q + q t^2\big).
```

Maximizing concave-quadratically over $`q \in (0, 1)`$ yields the unique maximizer $`q^\star = \frac{(1 + r)^2}{8r}`$ (interior to $`(0, 1)`$ for $`2\sqrt{2}-1 < r < 3 + 2\sqrt{2}`$) with exact value

```math
2 r q^\star\big(1 - q^\star + q^\star t^2\big) = \frac{(1 + r)^2}{8}.
```

Whenever $`r = \gamma L > 2\sqrt{2} - 1`$, we have $`(1 + r)^2 > 8`$, so $`\frac{(1 + r)^2}{8} > 1`$, strictly violating Theorem 1.1 already at $`N = 1`$ for **every** $`\lambda > 0`$.

---

## 3. Exact Over-Relaxation Threshold $`\lambda = \frac{1 + \sqrt{5}}{2}`$

In the $`N = 2`$ decomposition (`verify_two_step_golden_corner`), the $`2 \times 2`$ nonsmooth proximal block has exact eigenvalue factor

```math
\kappa_{\text{prox}}(\lambda) = \frac{4\lambda(1 + \lambda)(1 + \lambda - \lambda^2)}{(1 + 2\lambda)^2},
```

which changes sign precisely at $`\lambda = \varphi = \frac{1 + \sqrt{5}}{2}`$. Geometrically, for $`f \equiv 0`$ and piecewise-linear $`g`$ on $`\mathbb{R}`$ with asymmetric slopes across $`s = 0`$, when $`\lambda > \varphi`$ an over-relaxed step $`w_2 = w_1 + \lambda(y_1 - w_1)`$ overshoots the kink tightly enough that $`y_2`$ lands on the steeper branch of $`g`$ with $`4\gamma(1 + \lambda)[g(y_2) - g(0)] > \Vert w_1\Vert^2`$ (matching the 1D RPPA threshold of Gu & Yang 2020 and Taylor & Drori 2023).

---

## 4. Failure of Primal Initial Distance $`\Vert x_1 - s\Vert^2`$

Replacing the fixed-point distance $`\Vert w_1 - s - \gamma\nabla f(s)\Vert^2`$ by the first smooth iterate distance $`\Vert x_1 - s\Vert^2`$ fails even for $`g \equiv 0`$ and $`N = 1`$ well inside $`(0, 2\sqrt{2}-1]`$:

Take $`\mathcal{H} = \mathbb{R}`$, $`\gamma = 1`$, $`f(z) = \frac{r}{2}z^2`$ with $`r = \frac{7}{4} < 2\sqrt{2} - 1`$ (since $`(1 + \frac{7}{4})^2 = \frac{121}{16} < 8`$), $`g \equiv 0`$, $`s = 0`$, and $`w_1 = 1 + r = \frac{11}{4}`$. Then

```math
x_1 = \frac{w_1}{1 + r} = 1 \quad (\|x_1 - s\|^2 = 1), \qquad
y_1 = 2x_1 - w_1 = 1 - r = -\frac{3}{4},
```

so

```math
\frac{4\gamma\big[F(y_1) - F(s)\big]}{\|x_1 - s\|^2} = 2 r (1 - r)^2 = 2 \cdot \frac{7}{4} \cdot \frac{9}{16} = \frac{63}{32} > 1,
```

whereas dividing by $`\Vert w_1 - w^\star\Vert^2 = (1 + r)^2 = \frac{121}{16}`$ gives $`\frac{63/32}{121/16} = \frac{63}{242} < 1`$.

---

## 5. Non-Monotonicity of $`F(y_k)`$ and Failure of Conjugate-ADMM Domination

Two tempting proof shortcuts fail on elementary rational examples (`verify_structural_counterexamples`):

1. **Objective values $`F(y_k)`$ are NOT monotone decreasing—even from the global minimum**:
   On $`\mathbb{R}^2`$, let $`\gamma = \frac{1}{2}`$, $`\lambda = 1`$, $`f(z_1, z_2) = \frac{1}{2}z_1^2`$, $`g = \iota_{\lbrace z_1 = z_2\rbrace }`$, and $`w_1 = (3, -1)^\top`$. Then

```math
x_1 = (2, -1)^\top, \quad y_1 = (0, 0)^\top = s \implies F(y_1) = 0 = F(s),
```

   yet $`w_2 = w_1 + (y_1 - x_1) = (1, 0)^\top \neq w^\star = (0, 0)^\top`$, producing at the next step

```math
x_2 = \left(\frac{2}{3}, 0\right)^\top, \quad y_2 = \left(\frac{1}{6}, \frac{1}{6}\right)^\top \implies F(y_2) = \frac{1}{72} > F(y_1) = 0.
```

   Thus $`F(y_N)`$ cannot be bounded by monotonicity from earlier outputs; a genuine state-carrying Lyapunov potential involving $`w_{k+1}`$ is mandatory.

2. **Primal DRS outputs are NOT pointwise dominated by dual/conjugate ADMM iterates**:
   On $`\mathbb{R}`$ with $`\gamma = \frac{1}{2}`$, $`\lambda = 1`$, $`f(z) = \frac{1}{2}\max(z - \frac{1}{2}, 0)^2`$, $`g(z) = \frac{2}{3}|z|`$, and $`w_1 = 1`$, the second DRS output is $`y_2^{\text{DRS}} = \frac{1}{6}`$ whereas the aligned dual-ADMM shadow iterate is $`v_2 = 0`$, giving

```math
F(y_2^{\text{DRS}}) - F(v_2) = \frac{1}{9} > 0.
```

---

## 6. Why Two Distinct Potential Families and Split Bridges Are Required

### 6.1 Kink-Entry Drift and Linear-Orbit Compatibility on $`[7/9, 1]`$

Consider a 1D Huber + $`\ell_1`$ problem ($`\gamma = 1`$, $`f(z) = c|z| - \frac{c^2}{2r}`$ for $`|z| \ge c/r`$, $`g(z) = \tau|z|`$ with $`\tau = d - c > 0`$) along an orbit that sits in the linear smooth regime at steps $`x_k = (1 + \lambda)d`$, $`x_{k+1} = d`$, $`y_k = \lambda d > c/r`$, and hits the nonsmooth kink $`y_{k+1} = 0`$ while $`x_{k+2} = (1 - \lambda)d`$ remains in the linear branch (which requires $`\lambda < 1`$, so $`1 - \lambda > 0`$). For any candidate potential of the form

```math
\mathcal{V}_k = \|w_{k+1}\|^2 + k\lambda\big[k\lambda + 2(1 - \lambda)\big]\|d_k\|^2
 + 2k\big[\alpha_x f(x_k) + \alpha_n f(x_{k+1}) + \alpha_y f(y_k) + \lambda g(y_k)\big]
 + 2(u + k v)\langle w_{k+1}, a_{k+1}\rangle + \dots
```

with $`\alpha_x + \alpha_n + \alpha_y = \lambda`$, symbolic evaluation (`verify_huber_kink_and_startup_obstruction`) gives

```math
\mathcal{V}_{k+1} - \mathcal{V}_k = k\left(\frac{\alpha_y c^2}{r} - 2 v \lambda d c\right) + O(1).
```

Simultaneously, along an unending linear orbit ($`y_k > c/r`$, $`y_{k+1} > c/r`$), eliminating $`O(k)`$ growth forces $`v = c_{01} = 0`$ (`verify_linear_orbit_compatibility`). With $`v = 0`$, descent $`\mathcal{V}_{k+1} \le \mathcal{V}_k`$ for large $`k`$ at kink entry forces $`\alpha_y \le 0`$; combined with positivity of function weights, **$`\alpha_y = 0`$ is forced throughout under-relaxation $`\lambda < 1`$**. Setting $`\alpha_y = 0`$, $`\alpha_n = \frac{1}{2}`$, $`\alpha_x = \lambda - \frac{1}{2}`$, and $`c_{21} = (\frac{1}{2} + p)\lambda`$ eliminates both $`O(k)`$ obstructions simultaneously, yielding the exact 2-parameter compatible potential $`U_k^{(p, q)}`$ that closes $`[7/9, 1]`$.

### 6.2 Linear Huber Startup Cap on $`[7/5, \varphi]`$

Conversely, in the over-relaxed corner $`\lambda \in [7/5, \varphi]`$ where $`1 - \lambda < 0`$ allows $`\alpha_y = \lambda`$ ($`U_k^{\text{over}}`$), uniform unaugmented descent $`U_k^{\text{over}} \ge U_{k+1}^{\text{over}}`$ holds across all $`[7/5, 81/50]`$ only for $`k \ge 64`$. Propagating a single unsplit gradient correction $`U_k^{\text{over}} + \delta_k\Vert a_k\Vert^2`$ backward from $`\delta_{64} = 0`$ to $`k = 6`$ across the full interval $`[7/5, 81/50]`$ requires $`\delta_6 \ge \frac{243}{8} = 30.375`$. Yet on a 1D Huber function ($`g \equiv 0`$, $`r = 9/5 < r_*`$, $`\lambda = 3/2`$, $`k = 6`$), exact evaluation (`verify_huber_kink_and_startup_obstruction`) gives the hard analytical ceiling

```math
\inf_{z \ge k\lambda + 1 + 1/r} \frac{R^2 - U_k^{\text{over}}}{\|a_k\|^2} = k\lambda\left(1 + \frac{1}{r}\right) + \frac{3k}{8} + \frac{1}{r} - \frac{11}{4} \Bigg|_{k=6,\, \lambda=3/2,\, r=9/5} = \frac{253}{18} \approx 14.056 < \frac{243}{8}
```

(for instance, at the rational point $`z = 12`$, i.e. $`c = 1/12`$, the ratio equals $`\frac{31}{2} = 15.5 < \frac{243}{8}`$).

Moving the startup horizon from $`k = 6`$ to $`k = 10`$ raises this analytical ceiling, and splitting $`[7/5, 81/50]`$ into four subcells reduces the backward-accumulated weight at $`k = 10`$ down to $`\delta_{10} \in \lbrace 0, \frac{1}{16}, \frac{13}{16}, \frac{37}{8}\rbrace  \subset [0, 4.625]`$, comfortably below the $`k = 10`$ linear Huber cap on every subcell.
