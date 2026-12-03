# Tightness Constructions, Boundary Counterexamples, and Structural Lyapunov Obstacles

This document records the exact algebraic constructions establishing two facts:

1. **Optimality of every quantitative feature of Theorem 1.1** (the constant $`\frac{1}{4\gamma[1+(N-1)\lambda]}`$, the stepsize threshold $`r_* = 2\sqrt{2}-1`$, the relaxation threshold $`\varphi = \frac{1+\sqrt{5}}{2}`$, and the fixed-point initial distance $`\Vert w_1 - s - \gamma\nabla f(s)\Vert^2`$);
2. **Obstructions for specific proof strategies**, including non-monotonicity of $`F(y_k)`$, failure of conjugate-ADMM domination, kink-entry drift near $`\lambda=1`$, and normal reversal at constant smooth gradient.

The concrete replay checks equality fixtures, kink trajectories, planar gains and objective counterexamples. The formal proof constructs full orbits for equality and both threshold violations. [Concrete checks](../verifier/concrete_orbits.py) · [Formal sharpness](../lean/DrsConjecture/Sharpness.lean)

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

For $`2\sqrt{2}-1 \lt r \lt 2`$, choose $`q^\star=(1+r)^2/(8r)\in(0,1)`$. The ratio is $`(1+r)^2/8>1`$. For $`r\ge 2`$, take $`q=1/2`$. The ratio becomes $`r(1+t^2)/2>1`$ because $`t\ne 0`$. These admissible choices give a one-step violation for every $`r>2\sqrt{2}-1`$ and every $`\lambda>0`$.

---

## 3. Exact Over-Relaxation Threshold $`\lambda = \frac{1 + \sqrt{5}}{2}`$

In the over-relaxed branch of the [global two-step identity](10_two_step_bound.md), the explicit square has coefficient

```math
\kappa_{\text{prox}}(\lambda) = \frac{4\lambda(1 + \lambda)(1 + \lambda - \lambda^2)}{(1 + 2\lambda)^2},
```

which changes sign precisely at $`\lambda = \varphi = \frac{1 + \sqrt{5}}{2}`$. For an explicit counterexample at every $`\lambda>\varphi`$, take $`\gamma=w_1=1`$, $`f=0`$, $`b=(\lambda-1)/2`$, and $`g(z)=\max\{z,-bz\}`$. Since $`1\in\partial g(0)=[-b,1]`$, the first proximal point is $`y_1=0`$. The relaxed update gives $`w_2=1-\lambda=-2b`$, so $`y_2=-b`$ and $`g(y_2)=b^2`$. This exceeds $`1/[4(1+\lambda)]`$ because $`(\lambda-1)^2(1+\lambda)-1=\lambda(\lambda^2-\lambda-1)>0`$.

### A two-step proof for relaxed PPA

For $`f=0`$, the proximal block above gives a short proof for the entire two-step range. Translate the minimizer to zero and write $`h_i=\gamma(g(y_i)-g(0))`$, $`w=w_1`$, $`u=w-y_1`$, and $`v=w_2-y_2`$. Then $`y_1=w-u`$ and $`y_2=w-\lambda u-v`$. The subgradient inequalities at the two proximal points give

```math
h_1\le\langle u,y_1\rangle,\qquad
h_2\le\langle v,y_2\rangle,\qquad
h_2-h_1\le\langle v,y_2-y_1\rangle .
```

Set $`p=4\lambda(1+\lambda)/(1+2\lambda)`$ and $`q=4(1+\lambda)-p`$. Weighting the three inequalities by $`p,q,p`$ and completing the square gives

```math
\|w\|^2-4(1+\lambda)h_2
\ \ge\ \left\|w-\tfrac12(pu+qv)\right\|^2
 +\frac{4\lambda(1+\lambda)(1+\lambda-\lambda^2)}{(1+2\lambda)^2}\|u-v\|^2 .
```

Both weights are positive for $`\lambda>0`$. The coefficient of $`\|u-v\|^2`$ is nonnegative through $`\lambda=\varphi`$, proving the sharp two-step bound, including equality of the parameter with the endpoint.

### A three-step proof for relaxed PPA

Keep the same normalization and let $`u_i=w_i-y_i`$, so $`y_i=w-\lambda\sum_{j \lt i}u_j-u_i`$. Set

```math
S=4(1+2\lambda),\qquad b_0=0,\quad b_1=\frac{S\lambda}{1+4\lambda},\quad
b_2=\frac{2S\lambda}{1+3\lambda},\quad b_3=S,\qquad p_i=b_i-b_{i-1}.
```

For $`\lambda>0`$ the $`b_i`$ are strictly increasing. Multiply each inequality $`h_i\le\langle u_i,y_i\rangle`$ by $`p_i`$, and each adjacent inequality $`h_{i+1}-h_i\le\langle u_{i+1},y_{i+1}-y_i\rangle`$ by $`b_i`$ for $`i=1,2`$. The left sides sum to $`Sh_3`$. Substituting the three proximal points and completing the square gives

```math
\|w\|^2-Sh_3 \;\ge\;
\left\|w-\tfrac12\sum_{i=1}^3p_i u_i\right\|^2
+S\lambda\left(M_{11}\|X\|^2+2M_{12}\langle X,Z\rangle+M_{22}\|Z\|^2\right),
```

where $`X=(u_1-u_2)/(1+4\lambda)`$, $`Z=(u_2-u_3)/(1+3\lambda)`$, and

```math
M(\lambda)=
\begin{pmatrix}
1+3\lambda-2\lambda^2 & (1+\lambda)/2\\
(1+\lambda)/2 & 2(1+2\lambda-\lambda^2)
\end{pmatrix}.
```

At zero the first diagonal entry is $`1`$ and the determinant is $`7/4`$. At $`\varphi`$ they are $`\varphi-1`$ and $`3(2-\varphi)/4`$, both positive. For $`t=\lambda/\varphi\in[0,1]`$ the exact identity

```math
M(t\varphi)=(1-t)M(0)+tM(\varphi)+2t(1-t)\varphi^2 I
```

proves positive definiteness throughout the interval. This gives the sharp bound $`g(y_3)-g(0)\le\|w\|^2/[4\gamma(1+2\lambda)]`$, with equality attained by the orbit in Section 1. The three-step residual matrix is still positive definite at $`\varphi`$, so by continuity this fixed-horizon certificate also works on some interval above $`\varphi`$. The two-step counterexample already rules out that extension for a bound required at every horizon.

---

## 4. Failure of Primal Initial Distance $`\Vert x_1 - s\Vert^2`$

Replacing the fixed-point distance $`\Vert w_1 - s - \gamma\nabla f(s)\Vert^2`$ by the first smooth iterate distance $`\Vert x_1 - s\Vert^2`$ fails even for $`g \equiv 0`$ and $`N = 1`$ well inside $`(0, 2\sqrt{2}-1]`$:

Take $`\mathcal{H} = \mathbb{R}`$, $`\gamma = 1`$, $`f(z) = \frac{r}{2}z^2`$ with $`r = \frac{7}{4} \lt 2\sqrt{2} - 1`$ (since $`(1 + \frac{7}{4})^2 = \frac{121}{16} \lt 8`$), $`g \equiv 0`$, $`s = 0`$, and $`w_1 = 1 + r = \frac{11}{4}`$. Then

```math
x_1 = \frac{w_1}{1 + r} = 1 \quad (\|x_1 - s\|^2 = 1), \qquad
y_1 = 2x_1 - w_1 = 1 - r = -\frac{3}{4},
```

so

```math
\frac{4\gamma\big[F(y_1) - F(s)\big]}{\|x_1 - s\|^2} = 2 r (1 - r)^2 = 2 \cdot \frac{7}{4} \cdot \frac{9}{16} = \frac{63}{32} > 1,
```

whereas dividing by $`\Vert w_1 - w^\star\Vert^2 = (1 + r)^2 = \frac{121}{16}`$ gives $`\frac{63/32}{121/16} = \frac{63}{242} \lt 1`$.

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

## 6. How Orbit Examples Constrain the Potential

### 6.1 Kink-Entry Drift and Linear-Orbit Compatibility

Consider a 1D Huber + $`\ell_1`$ problem ($`\gamma = 1`$, $`f(z) = c|z| - \frac{c^2}{2r}`$ for $`|z| \ge c/r`$, $`g(z) = \tau|z|`$ with $`\tau = d - c > 0`$) along an orbit that sits in the linear smooth regime at steps $`x_k = (1 + \lambda)d`$, $`x_{k+1} = d`$, $`y_k = \lambda d > c/r`$, and hits the nonsmooth kink $`y_{k+1} = 0`$ while $`x_{k+2} = (1 - \lambda)d`$ remains in the linear branch (which requires $`\lambda \lt 1`$, so $`1 - \lambda > 0`$). For any candidate potential of the form

```math
\mathcal{V}_k = \|w_{k+1}\|^2 + k\lambda\big[k\lambda + 2(1 - \lambda)\big]\|d_k\|^2
 + 2k\big[\alpha_x f(x_k) + \alpha_n f(x_{k+1}) + \alpha_y f(y_k) + \lambda g(y_k)\big]
 + 2(u + k v)\langle w_{k+1}, a_{k+1}\rangle + \dots
```

with $`\alpha_x + \alpha_n + \alpha_y = \lambda`$, symbolic evaluation gives

```math
\mathcal{V}_{k+1} - \mathcal{V}_k = k\left(\frac{\alpha_y c^2}{r} - 2 v \lambda d c\right) + O(1).
```

Simultaneously, along an unending linear orbit ($`y_k > c/r`$, $`y_{k+1} > c/r`$), eliminating $`O(k)`$ growth forces $`v = c_{01} = 0`$. With $`v = 0`$, descent $`\mathcal{V}_{k+1} \le \mathcal{V}_k`$ for large $`k`$ at kink entry forces $`\alpha_y \le 0`$; combined with positivity of function weights, **$`\alpha_y = 0`$ is forced throughout under-relaxation $`\lambda \lt 1`$**. The unified potential chooses $`\alpha_n=5/16`$ and $`\alpha_x=\lambda-5/16`$. Its startup at step eight and its descent and terminal inequalities hold on $`[1/3,1]`$. [Potential and coefficients](11_underrelaxed_from_eight.md)

### 6.2 Normal reversal with a constant smooth gradient

A planar Huber function and projection onto a line keep the smooth gradient constant while the normal residual changes from $`e`$ to $`(1-\lambda)e`$. The resulting mixed term can make the earlier energy increase. Using $`x_{k+1}`$ as anchor and removing the $`\langle d_k,b_k\rangle`$ feature cancels this term. [Explicit orbit](05_overrelaxed_local_gain.md) · [Unified over-relaxed potential](07_unified_overrelaxation.md)

The equality orbit and both threshold violations are constructions of actual Lean DRS orbits. [Formal sharpness theorems](../lean/DrsConjecture/Sharpness.lean)
