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

In Section 5 of *"On the convergence rate of the Douglas-Rachford splitting algorithm"* ([arXiv:2509.06676v2](https://arxiv.org/abs/2509.06676v2); **Conjecture 5.1** in the arXiv HTML version, **Conjecture 2** in the PDF version), Hadi Abbaszadehpeivasti and Moslem Zamani conjectured the exact non-ergodic (last-iterate) objective suboptimality bound on the open parameter rectangle $`0 < \gamma L < 2\sqrt{2}-1`$, $`0 < \lambda < \frac{1+\sqrt{5}}{2}`$. We prove that this exact bound holds across the **entire half-closed parameter rectangle**, including both irrational upper endpoints.

### Theorem 1.1 (Exact Last-Iterate Rate of Relaxed DRS)

Let $`f`$ be convex and $`L`$-smooth ($`L > 0`$), $`g`$ be proper, closed, and convex on $`\mathcal{H}`$, and $`s \in \arg\min(f + g)`$. If

```math
0 < \gamma L \le r_* := 2\sqrt{2} - 1 \approx 1.828427, \qquad 0 < \lambda \le \varphi := \frac{1 + \sqrt{5}}{2} \approx 1.618034,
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

to an exact conical combination of valid scalar convex/cocoercive inequalities $`\sum_\alpha \mu_\alpha \mathcal{I}_\alpha`$ ($`\mu_\alpha \ge 0`$) plus a positive-semidefinite quadratic form $`\sum_{i,j=1}^m M_{ij}\langle u_i, u_j\rangle`$ ($`M \succeq 0`$) in finitely many Hilbert-space vectors $`u_1, \dots, u_m \in \mathcal{H}`$. Because the Gram matrix $`G_{ij} = \langle u_i, u_j\rangle_{\mathcal{H}}`$ of any finite tuple in any real Hilbert space $`\mathcal{H}`$ is symmetric positive semidefinite, $`\sum_{i,j} M_{ij}\langle u_i, u_j\rangle = \mathrm{tr}(M G) \ge 0`$ holds identically without any restriction on the dimension of $`\mathcal{H}`$.

#### Corollary 1.3 (Exact Last-Iterate Rate of Constant-Relaxation Proximal Point Algorithm up to $`\varphi`$)

Take $`f \equiv 0`$. Then $`f`$ is convex and $`L`$-smooth for every $`L > 0`$, so choosing $`L = r_*/\gamma`$ satisfies $`\gamma L \le r_*`$ for **every** stepsize $`\gamma > 0`$. Since $`\mathrm{prox}_{\gamma f} = \mathrm{Id}`$, the iteration reduces to the constant-relaxation Proximal Point Algorithm (RPPA)

```math
y_k = \mathrm{prox}_{\gamma g}(w_k), \qquad w_{k+1} = (1 - \lambda)w_k + \lambda y_k.
```

Theorem 1.1 immediately yields, for **every** $`\gamma > 0`$, **every** $`0 < \lambda \le \frac{1+\sqrt{5}}{2}`$, **every** proper closed convex $`g : \mathcal{H} \to \mathbb{R} \cup \lbrace +\infty\rbrace`$, and **every** integer $`N \ge 1`$,

```math
g(y_N) - g(s) \le \frac{\|w_1 - s\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

In general dimension $`\dim\mathcal{H} \ge 2`$, this extends the previously established exact last-iterate objective bound of Wang, Ma, Yang, and Zhou (2024, `arXiv:2410.08890`, proven for $`\lambda \in (0, \sqrt{2}]`$) across the remaining interval $`(\sqrt{2}, \varphi]`$.

#### Corollary 1.4 (Stepsize Monotonicity via Rational Smoothness Caps)

If $`f`$ is convex and $`L`$-smooth with $`0 < \gamma L \le \rho`$, then $`f`$ is also $`(\rho/\gamma)`$-smooth. Consequently, establishing Theorem 1.1 at a rational smoothness parameter $`\rho \in \mathbb{Q}_{>0}`$ satisfying $`(1 + \rho)^2 > 8`$ (equivalently $`\rho > 2\sqrt{2}-1`$) proves the theorem simultaneously for **all** $`0 < \gamma L \le \rho`$, and in particular on the closed target interval $`(0, 2\sqrt{2}-1]`$. The three rational caps used in our multi-step proofs satisfy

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

## 3. Horizon $`N = 1`$ Across All $`\lambda > 0`$ and $`0 < \gamma L \le 2\sqrt{2}-1`$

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

Every bracketed slack is nonnegative by cocoercivity of $`f`$ and convexity of $`g`$, and the final coefficient $`\frac{8 - (1+r)^2}{16}`$ is nonnegative if and only if $`0 < r \le 2\sqrt{2} - 1`$. Thus Theorem 1.1 holds for $`N = 1`$ across all $`\lambda > 0`$ and $`0 < \gamma L \le 2\sqrt{2}-1`$.

Henceforth we assume $`N \ge 2`$. We partition $`(0, \varphi]`$ into 11 contiguous intervals governed by four complementary Lyapunov and envelope engines.

---

## 4. Engine I: Small Under-Relaxation $`(0, 1/3]`$

For small $`\lambda \to 0^+`$, any fixed finite-step startup window $`m`$ has physical horizon $`m\lambda \to 0`$, so fixed-step SDP templates cannot absorb initial transient energy uniformly as $`\lambda \downarrow 0`$. Instead, define the unshifted discrete energy at iterate $`i \ge 1`$ (with $`t_i := (i - 1)\lambda`$, $`u_i := i\lambda`$, $`B_i := a_i - a_{i+1}`$, $`D_i := d_i - d_{i+1}`$):

```math
E_i := \|x_i + a_i\|^2 + 2 t_i\big[f(x_i) + g(y_i)\big] + t_i(t_i + 2)\|d_i\|^2.
```

### 4.1 Local Energy Identity and Three-Point Terminal Schur Complement

For a parameter $`\theta_i \in [0, 2)`$, define $`J_i := \langle a_i, x_i\rangle - f(x_i)`$ and $`S_i := f(x_i) - f(x_{i+1}) - \langle a_{i+1}, x_i - x_{i+1}\rangle`$. Write $`M_i^g = \langle \xi_i-\xi_{i+1}, y_i-y_{i+1}\rangle`$ and $`M_i^f = \langle B_i, x_i-x_{i+1}\rangle-\|B_i\|^2/r`$. Both are nonnegative by adding the two directed interpolation inequalities for the same pair. Exact algebraic rearrangement (verified in [`verifier/underrelaxed_mid_and_gap.py`](../verifier/underrelaxed_mid_and_gap.py), `verify_three_point_terminal_and_local_energy`) yields

```math
\begin{aligned}
E_i - E_{i+1}
&= 2\lambda I_i + 2 u_i\big[g(y_i) - g(y_{i+1}) - \langle \xi_{i+1}, y_i - y_{i+1}\rangle\big] \\
&\quad + (2 - \theta_i)\left[\lambda\Big(J_i - \tfrac{\|a_i\|^2}{2r}\Big) + u_i\Big(S_i - \tfrac{\|B_i\|^2}{2r}\Big) + \frac{\lambda}{2r}\left\|a_i + \frac{2r i D_i}{2 - \theta_i}\right\|^2\right] \\
&\quad + \theta_i(\lambda J_i + u_i S_i)
 + i\left[2(1 + t_i) - \left(\lambda + \frac{2r}{2 - \theta_i}\right)u_i\right]\|D_i\|^2
 + i\left[\frac{2 t_i}{r} - 2 + \frac{(2 - \theta_i)\lambda}{2r}\right]\|B_i\|^2 \\
&\quad + 2i(1+t_i) M_i^g + 2i t_i M_i^f.
\end{aligned}
```

At the terminal iterate $`N = K + 1`$ ($`T := K\lambda = (N-1)\lambda`$), setting $`q_N := x_N - (T + 2)d_N`$, $`c_N := \nabla f(y_N)`$, and $`k_T := \frac{4(1+T)}{2+T}`$ gives the exact three-point terminal identity

```math
E_N - 4(1 + T)\big[f(y_N) + g(y_N)\big]
= \text{(nonnegative convex/cocoercive slacks)} + \|q_N + a_N - \tfrac{1}{2}k_T c_N\|^2 + \frac{3T + 4}{r}\|a_N\|^2 + 2 B_T\langle a_N, c_N\rangle + C_T\|c_N\|^2,
```

where $`B_T = \frac{k_T}{2}\big(1 - \frac{1+T}{r}\big)`$ and $`C_T = \frac{2(1+T)}{r} - \frac{k_T^2}{4}`$. Taking the Schur complement with respect to $`(a_N, c_N)`$ at fixed $`q_N`$ yields

```math
E_N - 4(1 + T)\big[f(y_N) + g(y_N)\big] \ge \kappa(T, r)\|q_N\|^2,
```

with rational function

```math
\kappa(T, r) = \frac{T^3 + (10 - 2r)T^2 + 2(11 - 3r - r^2)T + 2\big[8 - (1 + r)^2\big]}{T^3 + (10 + r)T^2 + (22 + 4r)T + 14 + 4r}.
```

Crucially, $`\partial_r \kappa(T, r) < 0`$ for all $`T, r > 0`$, and at the exact threshold $`r = r_* = 2\sqrt{2}-1`$ where the constant term vanishes, $`\kappa(T, r_*)`$ satisfies the exact rationalized bound

```math
5(2 + T)\kappa(T, r_*) \ge 2T \qquad (\forall T > 0).
```

### 4.2 Regimes 1–3: Outward-Rounded Integral & Triangular Envelopes on $`(0, 1/14]`$

Let $`H_i=2+2T-t_i`$, $`\tau'=\min(\tau,2+2T)`$, $`w_i=c(1-t_i/\tau')_+`$ and $`\theta_i=w_i/H_i`$. The cutoff $`\tau'\le2+2T`$ makes $`\theta_i`$ nonincreasing. Summation by parts in $`\sum_i\theta_i(\lambda J_i+u_i S_i)`$, followed by the backward representation of $`x_i-H_i d_i`$, gives a quadratic budget in $`B_i,D_i,q_N`$.

The rational verifier uses $`\tau`$ for its envelope. When $`2+2T<\tau`$, replacing the cutoff changes the local diagonal coefficient by at most $`a t_i(\tau-2-2T)/[\tau(2+2T)]\le1/25`$, where $`a=(1+1/\rho)c`$. For $`(\tau,a)=(11/4,3)`$ and $`(16/7,13/4)`$, substitute $`t_i\le T`$ and complete the square in $`T`$. The original local diagonal coefficient is at least one in this range. Consequently the actual coefficient is at least $`24/25`$ of the grid coefficient, while clipping decreases the numerator weights. Each budget term is homogeneous of degree $`-1`$ in the diagonal coefficients.

- On $`(0,1/64]`$ the endpoint envelope uses $`\rho=11/6`$, the terminal estimate $`5(2+T)\kappa(T,r_*)\ge2T`$, and outward rational rounding on a $`10^{-8}`$ lattice for $`T\le128`$ with an analytic tail. The budget including the clipping factor is at most $`(25/24)(3799923/4000000)<1`$.
- On $`[1/64,1/20]`$ and $`[1/20,1/14]`$ the triangular verifier uses $`\rho=64/35`$ and $`\kappa(T,\rho)\ge\kappa(\lambda,\rho)>0`$. The resulting bounds are $`(25/24)(90760411/100000000)<1`$ and $`4738913/5000000<1`$. In the second band $`\tau=48/25<2`$.

### 4.3 Regime 4: Variational Star-Startup & Shifted Tail on $`[1/14, 1/3]`$

On $`\lambda \in [1/14, 1/3]`$ at $`\rho = 64/35`$, define the **shifted potential**

```math
W_i := E_i - \frac{(i - 2)\lambda}{\rho}\|a_i\|^2 \qquad (i \ge 2).
```

- **Finite prefix $`2 \le N < m(\lambda) := \lceil 3/\lambda \rceil`$** ($`T < 3`$): Verified directly across 2,978 adaptive dyadic $`(\lambda, T)`$ cells with maximum rational budget $`\frac{99917957}{100000000} < 1`$.
- **Variational star-startup $`R^2 \ge W_{m(\lambda)}`$**: For $`m = m(\lambda) \in \lbrace 10, \dots, 42\rbrace`$ (covering $`[3/m, \min(1/3, 3/(m-1))]`$ across 33 intervals, plus $`m = 9`$ at $`\lambda = 1/3`$), pairing only the star of interpolation inequalities between step $`i < m`$ and step $`m`$ (plus anchors at $`0`$) with closed-form rational weights clears all $`\lambda`$-denominators after multiplication by $`\lambda`$, yielding a quadratic matrix polynomial $`M_m(\lambda)`$ of size $`(2m - 1) \times (2m - 1)`$. On each subinterval $`[a, b]`$, $`M_m(\lambda)`$ is certified positive semidefinite by checking its quadratic Bernstein control matrices $`M_m(a)`$, $`2 M_m(\frac{a+b}{2}) - \frac{M_m(a) + M_m(b)}{2}`$, and $`M_m(b)`$ via exact rational pivoted $`P M P^\top = L D L^\top`$ factorization (`pivoted_ldlt_psd`, all **100 Bernstein control matrices** verified in exact `fractions.Fraction` arithmetic via `verify_star_startup_interval`).
- **Infinite tail $`i \ge m(\lambda)`$ and terminal**: Once $`i\lambda \ge 3`$ and $`\lambda \le 1/3`$, the $`2 \times 2`$ quadratic form in $`(D_i, B_i)`$ inside $`W_i - W_{i+1}`$ has strictly positive diagonal entries $`p = 2 - \lambda + \frac{2(1-\lambda)v}{\lambda} > 0`$, $`b = \frac{2}{\rho} - \frac{2v}{\lambda} - \frac{v^2}{\rho} > 0`$ and concave determinant in $`v = 1/i \in (0, \lambda/3]`$, verified positive at both endpoints $`v = 0`$ and $`v = \lambda/3`$ in exact `MVPoly` polynomial arithmetic and formally proved in Lean 4 (`DrsConjecture.shifted_tail_descent_small`). And since $`(i - 2)\lambda < (i - 1)\lambda = T`$, $`W_N \ge E_N - \frac{T}{\rho}\Vert a_N\Vert^2 \ge 4(1 + T)[f(y_N) + g(y_N)]`$ holds by the scaled three-point terminal determinant for all $`T \ge 3-\lambda > 1`$.

---

## 5. Engine II: Mid Under-Relaxation $`[1/3, 7/9]`$

At $`\rho = 11/6 > r_*`$, let $`V_i := E_i - \frac{(i - 1)\lambda}{\rho}\Vert a_i\Vert^2`$ be the **scaled potential** and $`W_i = E_i - \frac{(i - 2)\lambda}{\rho}\Vert a_i\Vert^2`$ the **shifted potential** ([`verifier/underrelaxed_mid_and_gap.py`](../verifier/underrelaxed_mid_and_gap.py)):

1. **Three-point terminal positivity ($`T \ge 1`$)**: Substituting $`r = 11/6`$ into the scaled terminal determinant gives

```math
\Delta_{\text{term}}(T, \tfrac{11}{6}) = 12 T^2 + \frac{71}{9}T - \frac{1}{9} = 12(T - 1)^2 + \frac{287}{9}(T - 1) + \frac{178}{9} > 0 \qquad (\forall T \ge 1).
```

   Since $`W_N \ge V_N`$ for all $`N \ge 2`$, both $`V_N`$ and $`W_N`$ dominate $`4(1 + T)[f(y_N) + g(y_N)]`$ whenever $`(N - 1)\lambda \ge 1`$.
2. **Regime 5: $`\lambda \in [1/3, 2/3]`$** ([`01_interval_1_3_to_2_3.json`](../certificates/01_interval_1_3_to_2_3.json)):
   - Fixed-horizon rational Bernstein certificates prove $`N = 2..7`$ on $`[1/3, 1/2]`$ and $`N = 2..5`$ on $`[1/2, 2/3]`$.
   - Exact rational `LDL^T` startup certificates prove $`R^2 \ge V_m`$ for $`m \in \lbrace 6, 7\rbrace`$ on $`[1/2, 2/3]`$ (giving $`N = 6, 7`$ since $`(m-1)\lambda \ge 5/2 \ge 1`$) and for $`m \in \lbrace 8, 9, 10\rbrace`$ on $`[1/3, 2/3]`$ (giving $`N = 8, 9, 10`$ since $`(m-1)\lambda \ge 7/3 \ge 1`$).
   - For all $`i \ge 10`$ on $`[1/3, 2/3]`$, $`V_i - V_{i+1}`$ reduces to a $`2 \times 2`$ form in $`(D_i, B_i)`$ whose determinant is concave in $`v = 1/i \in [0, 1/10]`$ and strictly positive at $`v = 0`$ and $`v = 1/10`$. Thus $`R^2 \ge V_{10} \ge V_{11} \ge \dots \ge V_N \ge 4 A_N[f(y_N)+g(y_N)]`$ for all $`N \ge 10`$.
3. **Regime 6: $`\lambda \in [2/3, 7/9]`$** ([`02_interval_2_3_to_7_9.json`](../certificates/02_interval_2_3_to_7_9.json)):
   - Fixed-horizon rational Bernstein certificates prove $`N = 2..5`$ on $`[2/3, 7/9]`$.
   - An exact rational `LDL^T` startup certificate proves $`R^2 \ge W_6`$ on $`[2/3, 7/9]`$.
   - For all $`i \ge 6`$ on $`[2/3, 7/9]`$, the shifted-potential $`2 \times 2`$ determinant is concave in $`v = 1/i \in [0, 1/6]`$ and positive at $`v = 0`$ and $`v = 1/6`$, yielding $`R^2 \ge W_6 \ge W_7 \ge \dots \ge W_N \ge 4 A_N[f(y_N)+g(y_N)]`$ for all $`N \ge 6`$ (as $`(N-1)\lambda \ge 10/3 \ge 1`$).

---

## 6. Engine III: Function-Value Redistributed Potential on $`[7/9, 1]`$

As $`\lambda`$ approaches $`1`$ at $`\rho = 373/204 > r_*`$, neither the single-gradient potentials $`(V_i, W_i)`$ nor the unredistributed over-relaxed potential can descend across all 1D piecewise-linear/Huber orbits:

- In $`V_i`$ and $`W_i`$, the purely algebraic $`2 \times 2`$ step determinant vanishes at $`\lambda = 1, v = 0`$ and turns negative near $`(\lambda, r) = (1, r_*)`$;
- In any potential placing function-value weight $`2k\alpha_y f(y_k)`$ on $`y_k`$, a 1D Huber + $`\tau|z|`$ trajectory entering the nonsmooth kink $`y_{k+1} = 0`$ produces an $`O(k)`$ upward jump $`U_{k+1} - U_k = k(\frac{\alpha_y c^2}{r} - 2\eta\lambda d c) + O(1)`$, while a pure linear Huber segment $`f(z) = c z - c_f`$ ($`c_f = c^2/(2r)`$) produces $`U_{k+1} - U_k = 2\lambda c_f k + O(1)`$ unless $`f(y_k)`$ is redistributed onto $`(x_k, x_{k+1})`$ and the cross-feature slopes satisfy linear-orbit compatibility (proved symbolically in `verify_linear_orbit_compatibility`).

Setting $`b_k := \frac{1}{2}a_{k+1}`$ and $`v_k := \frac{1}{2}(a_{k+1} - a_k)`$ in unit-stepsize coordinates (or $`b_k = a_{k+1}, v_k = a_{k+1}-a_k`$ in the convention of Eq. (2) below), we introduce the **2-parameter compatible redistributed potential** (written in unit-stepsize $`\gamma = 1`$ variables with $`b_k := a_{k+1}`$, $`v_k := a_{k+1} - a_k`$):

```math
\begin{aligned}
U_k^{(p, q)} &:= \|w_{k+1}\|^2 + k\lambda\big[k\lambda + 2(1 - \lambda)\big]\|d_k\|^2
 + 2k\Big[\big(\lambda - \tfrac{1}{2}\big)f(x_k) + \tfrac{1}{2}f(x_{k+1}) + \lambda g(y_k)\Big] \\
&\quad + 2p\langle w_{k+1}, b_k\rangle + 2k\lambda\big(\tfrac{1}{2} + p\big)\langle d_k, b_k\rangle
 + 2k q\langle d_k, v_k\rangle + k\langle b_k, v_k\rangle.
\end{aligned}
```

Along any constant-gradient linear segment ($`b_k = a_k = c`$, $`v_k = 0`$), the $`O(k)`$ drift cancels identically, leaving the $`k`$-independent negative drift $`U_{k+1}^{(p, q)} - U_k^{(p, q)} = -2\lambda c_f \le 0`$.

At $`\rho = 373/204 > r_*`$:

1. **Finite horizons $`N = 2..9`$ on $`[7/9, 1]`$** ([`03_interval_7_9_to_1_prefix.json`](../certificates/03_interval_7_9_to_1_prefix.json)): Certified directly by rational Bernstein certificates across $`[7/9, 8/9]`$ and $`[8/9, 1]`$ for $`N = 2..8`$ and across $`[7/9, 5/6], [5/6, 8/9], [8/9, 17/18], [17/18, 1]`$ for $`N = 9`$.
2. **Regime 7: $`\lambda \in [7/9, 8/9]`$, $`N \ge 10`$** ([`04_interval_7_9_to_1_tail.json`](../certificates/04_interval_7_9_to_1_tail.json), Cell 1): With $`(p, q) = (-9/32, 53/64)`$ and $`\delta_{10} = 0`$, three exact rational `LDL^T` certificates establish:
   - **Startup ($`k = 10`$)**: $`R^2 \ge U_{10}^{(p, q)}`$ (`M0` rank 42/62, `Ms` rank 21/31);
   - **Uniform tail descent ($`k = 10 + t, \forall t \ge 0`$)**: $`U_k^{(p, q)} \ge U_{k+1}^{(p, q)}`$ for all $`k \ge 10`$ (`M0, Mt, Ms, Mts` ranks `14, 8, 7, 4`);
   - **Terminal ($`k = 10 + t, \forall t \ge 0`$)**: $`U_k^{(p, q)} \ge 4[1 + (k-1)\lambda][f(y_k) + g(y_k)]`$ for all $`k \ge 10`$ (ranks `11, 6, 5, 3`).
3. **Regime 8: $`\lambda \in [8/9, 1]`$, $`N \ge 10`$** ([`04_interval_7_9_to_1_tail.json`](../certificates/04_interval_7_9_to_1_tail.json), Cell 2): With $`(p, q) = (-17/64, 47/64)`$ and $`\delta_{10} = 1/16`$, four exact rational `LDL^T` certificates establish:
   - **Corrected startup ($`k = 10`$)**: $`R^2 \ge U_{10}^{(p, q)} + \frac{1}{16}\Vert a_{10}\Vert^2`$;
   - **Single-step bridge ($`k = 10 \to 11`$)**: $`U_{10}^{(p, q)} + \frac{1}{16}\Vert a_{10}\Vert^2 \ge U_{11}^{(p, q)}`$;
   - **Uniform tail descent ($`k = 11 + t, \forall t \ge 0`$)**: $`U_k^{(p, q)} \ge U_{k+1}^{(p, q)}`$ for all $`k \ge 11`$;
   - **Terminal ($`k = 10 + t, \forall t \ge 0`$)**: $`U_k^{(p, q)} \ge 4[1 + (k-1)\lambda][f(y_k) + g(y_k)]`$ for all $`k \ge 10`$ (at $`N = 10`$, $`R^2 \ge U_{10}^{(p, q)} + \frac{1}{16}\Vert a_{10}\Vert^2 \ge U_{10}^{(p, q)}`$ immediately yields the $`N = 10`$ bound, while $`N \ge 11`$ passes through the bridge into uniform descent).

---

## 7. Engine IV: Over-Relaxation and Golden-Ratio Corner $`[1, \varphi]`$

For $`\lambda \in [1, \varphi]`$, $`1 - \lambda \le 0`$ reverses the sign of $`x_{k+1} = (1 - \lambda)d_k`$ at kink entry, allowing a single 7-feature unredistributed potential $`U_k^{\text{over}}`$ (in half-step coordinates $`b_k = \frac{1}{2}\hat{a}_{k+1}, v_k = \frac{1}{2}(\hat{a}_{k+1} - \hat{a}_k)`$):

```math
\begin{aligned}
U_k^{\text{over}} &:= \|w_{k+1}\|^2 + 2k\lambda\big[f(y_k) + g(y_k)\big] + k\lambda\big[k\lambda + 2(1 - \lambda)\big]\|d_k\|^2 \\
&\quad - \langle w_{k+1}, b_k\rangle - \frac{1}{4}\langle w_{k+1}, v_k\rangle + \left(\frac{7}{4} + k\lambda\right)\langle d_k, b_k\rangle + \left(-\frac{23}{4} + 3k\right)\langle d_k, v_k\rangle \\
&\quad + \left(2 - \frac{3}{8}k\right)\|b_k\|^2 + \left(-\frac{15}{4} + \frac{3}{4}k\right)\langle b_k, v_k\rangle + \frac{17}{4}\|v_k\|^2.
\end{aligned}
```

([`verifier/overrelaxed_and_corner.py`](../verifier/overrelaxed_and_corner.py))

1. **Regime 9: $`\lambda \in [1, 6/5]`$ at $`\rho = 11/6 > r_*`$** ([`05_interval_1_to_6_5.json`](../certificates/05_interval_1_to_6_5.json)):
   - Direct rational Bernstein certificates prove $`N = 2..5`$;
   - Exact rational `LDL^T` certificates prove startup $`R^2 \ge U_6^{\text{over}}`$, uniform descent $`U_k^{\text{over}} \ge U_{k+1}^{\text{over}}`$ for all $`k \ge 6`$, and terminal $`U_k^{\text{over}} \ge 4 A_k[f(y_k)+g(y_k)]`$ for all $`k \ge 1`$.
2. **Regime 10: $`\lambda \in [6/5, 7/5]`$ at $`\rho = 11/6 > r_*`$** ([`06_interval_6_5_to_7_5.json`](../certificates/06_interval_6_5_to_7_5.json)):
   - Direct rational Bernstein certificates prove $`N = 2..5`$ across $`[6/5, 7/5]`$, and terminal holds from $`k = 1`$ across $`[6/5, 7/5]`$.
   - Delayed startups and subinterval descents stitch seamlessly:
     - `startup` at $`k = 6`$ on $`[6/5, 7/5]`$ covers $`N = 6`$ everywhere and initiates `descent` from $`k = 6`$ on $`[6/5, 13/10]`$;
     - `startup` at $`k = 7`$ on $`[13/10, 7/5]`$ covers $`N = 7`$ there and initiates `descent` from $`k = 7`$ on $`[13/10, 27/20]`$;
     - `startup` at $`k = 8`$ on $`[27/20, 7/5]`$ initiates `descent` from $`k = 8`$ across all of $`[6/5, 7/5]`$.
3. **Regime 11: $`\lambda \in [7/5, \varphi]`$ at $`\rho = 373/204 > r_*`$**:
   - **Horizon $`N = 2`$ up to the exact golden ratio $`\varphi = \frac{1+\sqrt{5}}{2}`$**:
     - On $`[7/5, 37/25]`$: certified by rational Bernstein certificate `N2` in [`07_interval_7_5_to_phi_base.json`](../certificates/07_interval_7_5_to_phi_base.json).
     - On $`[37/25, \varphi]`$ (`verify_two_step_golden_corner`, formally proved in Lean 4 as `DrsConjecture.drs_two_step_golden_bound`): exact rational Schur complement after eliminating $`w_1`$ splits block-diagonally into a $`3 \times 3`$ smooth block (whose three `LDL^T` diagonal pivot numerators have strictly positive Bernstein coefficients on $`[37/25, 5/3] \supset [37/25, \varphi]`$ at $`\rho = 373/204`$) and a $`2 \times 2`$ nonsmooth proximal block

```math
\kappa_{\text{prox}}(\lambda)\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}, \qquad \kappa_{\text{prox}}(\lambda) = \frac{4\lambda(1 + \lambda)(1 + \lambda - \lambda^2)}{(1 + 2\lambda)^2} \ge 0 \iff 0 < \lambda \le \varphi = \frac{1 + \sqrt{5}}{2}.
```

   - **Horizons $`N \ge 3`$ via rational superset $`[7/5, 81/50] \supset [7/5, \varphi]`$**: Since $`(2 \cdot \frac{81}{50} - 1)^2 = \frac{3136}{625} > 5`$, we have $`\varphi < \frac{81}{50} = 1.62`$, and for $`N \ge 3`$ the rational bound extends slightly past $`\varphi`$ up to $`81/50`$:
     - $`N = 3..7`$: rational Bernstein certificates in `07_interval_7_5_to_phi_base.json`;
     - $`N = 8, 9`$: subinterval rational Bernstein certificates in [`08_interval_7_5_to_phi_split.json`](../certificates/08_interval_7_5_to_phi_split.json);
     - $`N \ge 10`$: Partition $`[7/5, 81/50]`$ into four subcells $`[7/5, 29/20], [29/20, 3/2], [3/2, 39/25], [39/25, 81/50]`$. On each subcell, an exact $`k = 10`$ startup $`R^2 \ge U_{10}^{\text{over}} + \delta_{10}\Vert a_{10}\Vert^2`$ ($`\delta_{10} \in \lbrace 0, \frac{1}{16}, \frac{13}{16}, \frac{37}{8}\rbrace`$) feeds into 35 exact single-step bridges $`U_k^{\text{over}} + \delta_k\Vert a_k\Vert^2 \ge U_{k+1}^{\text{over}} + \delta_{k+1}\Vert a_{k+1}\Vert^2`$ ($`k = 10, \dots, 44`$) reaching $`\delta_{45} = 0`$, followed by 19 common unaugmented bridges $`U_k^{\text{over}} \ge U_{k+1}^{\text{over}}`$ ($`k = 45, \dots, 63`$), uniform descent $`U_k^{\text{over}} \ge U_{k+1}^{\text{over}}`$ for all $`k \ge 64`$, and uniform terminal $`U_k^{\text{over}} \ge 4 A_k[f(y_k)+g(y_k)]`$ for all $`k \ge 1`$. Because $`\delta_k \ge 0`$ at every step, $`R^2 \ge U_N^{\text{over}} + \delta_N\Vert a_N\Vert^2 \ge U_N^{\text{over}} \ge 4 A_N[f(y_N)+g(y_N)]`$ holds for every integer $`N \ge 10`$.
     - *Structural necessity probe*: A dedicated conic SDP search tested whether the 159 bridge links ($`k = 10 \to 45 \to 64`$) could be replaced by a 7-feature affine in $`k`$ uniform tail descent starting at $`m \le 32`$ over the full interval $`[7/5, 81/50]`$, halves $`[7/5, 3/2], [3/2, 81/50]`$, or quarters $`[7/5, 29/20], [29/20, 3/2], [3/2, 39/25], [39/25, 81/50]`$ at $`\rho = 373/204`$; all seven conic SDP instances returned infeasible (`NONE in m<=32`), confirming that the verified `LDL^T` bridges in `07`/`08` remain essential.

---

## 8. Master Coverage & Exact Verification Map

Every point of $`(0, 2\sqrt{2}-1] \times (0, \frac{1+\sqrt{5}}{2}] \times \mathbb{Z}_{\ge 1}`$ is covered with exact endpoint overlap by the 12 rows below:

| Row | $`\lambda`$ Regime | Horizons $`N`$ | Certified $`\gamma L`$ Cap | Proof Mechanism | Certificate File / Verifier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 0 | $`(0, \infty)`$ | $`N = 1`$ | $`2\sqrt{2}-1`$ (exact) | Closed-form 6-slack + 3-square identity | `bernstein_core.verify_one_step_theorem` |
| 1 | $`(0, \frac{1}{64}]`$ | $`N \ge 2`$ | $`2\sqrt{2}-1`$ ($`\rho_{\text{diss}} = \frac{11}{6}`$) | Integral dissipation envelope + exact $`r_*`$ terminal | `small_relaxation.verify_endpoint_envelope` |
| 2 | $`[\frac{1}{64}, \frac{1}{20}]`$ | $`N \ge 2`$ | $`\frac{64}{35} > r_*`$ | Outward-rounded rational triangular sum $`< 0.9077`$ | `small_relaxation.verify_shifted_triangular_band` |
| 3 | $`[\frac{1}{20}, \frac{1}{14}]`$ | $`N \ge 2`$ | $`\frac{64}{35} > r_*`$ | Outward-rounded rational triangular sum $`< 0.9478`$ | `small_relaxation.verify_shifted_triangular_band` |
| 4 | $`[\frac{1}{14}, \frac{1}{3}]`$ | $`N \ge 2`$ | $`\frac{64}{35} > r_*`$ | 2,978 prefix cells + 33 Bernstein star-startups + shifted tail | `small_relaxation.verify_star_startup_interval` |
| 5 | $`[\frac{1}{3}, \frac{2}{3}]`$ | $`N \ge 2`$ | $`\frac{11}{6} > r_*`$ | Direct $`N=2..7`$, scaled starts $`V_6..V_{10}`$, exact tail + 3-pt terminal | [`01_interval_1_3_to_2_3.json`](../certificates/01_interval_1_3_to_2_3.json) |
| 6 | $`[\frac{2}{3}, \frac{7}{9}]`$ | $`N \ge 2`$ | $`\frac{11}{6} > r_*`$ | Direct $`N=2..5`$, shifted start $`W_6`$, exact tail + 3-pt terminal | [`02_interval_2_3_to_7_9.json`](../certificates/02_interval_2_3_to_7_9.json) |
| 7 | $`[\frac{7}{9}, \frac{8}{9}]`$ | $`N \ge 2`$ | $`\frac{373}{204} > r_*`$ | Direct $`N=2..9`$; redistributed $`U_k^{(-9/32, 53/64)}`$ from $`k=10`$ ($`\delta_{10}=0`$) | [`03_interval_7_9_to_1_prefix.json`](../certificates/03_interval_7_9_to_1_prefix.json), [`04_interval_7_9_to_1_tail.json`](../certificates/04_interval_7_9_to_1_tail.json) |
| 8 | $`[\frac{8}{9}, 1]`$ | $`N \ge 2`$ | $`\frac{373}{204} > r_*`$ | Direct $`N=2..9`$; redistributed $`U_k^{(-17/64, 47/64)}`$, $`\delta_{10}=\frac{1}{16} \to U_{11}`$ | [`03_interval_7_9_to_1_prefix.json`](../certificates/03_interval_7_9_to_1_prefix.json), [`04_interval_7_9_to_1_tail.json`](../certificates/04_interval_7_9_to_1_tail.json) |
| 9 | $`[1, \frac{6}{5}]`$ | $`N \ge 2`$ | $`\frac{11}{6} > r_*`$ | Direct $`N=2..5`$; $`U_k^{\text{over}}`$ startup & descent from $`k=6`$, terminal $`k \ge 1`$ | [`05_interval_1_to_6_5.json`](../certificates/05_interval_1_to_6_5.json) |
| 10 | $`[\frac{6}{5}, \frac{7}{5}]`$ | $`N \ge 2`$ | $`\frac{11}{6} > r_*`$ | Direct $`N=2..5`$; delayed startups/descents at $`k=6, 7, 8`$, terminal $`k \ge 1`$ | [`06_interval_6_5_to_7_5.json`](../certificates/06_interval_6_5_to_7_5.json) |
| 11 | $`[\frac{7}{5}, \frac{1+\sqrt{5}}{2}]`$ | $`N \ge 2`$ | $`\frac{373}{204} > r_*`$ | Exact golden $`N=2`$; direct $`N=3..9`$; 4-cell $`k=10\to 45\to 64`$ bridges + tail | [`07_interval_7_5_to_phi_base.json`](../certificates/07_interval_7_5_to_phi_base.json), [`08_interval_7_5_to_phi_split.json`](../certificates/08_interval_7_5_to_phi_split.json) |

Combining Rows 0–11 completes the proof of Theorem 1.1. $`\square`$

---

## 9. Lean 4 + Mathlib Formalization & Pure-Stdlib Kernel Unification

- **Pure-Stdlib Rational Verification**: All matrix positivity checks in [`../tiny_kernel.py`](../tiny_kernel.py) (275 certificates, 763 PSD matrices, 13,522 exact pivots) and [`../verify_all.py`](../verify_all.py) (6 stages, including all 100 star-startup Bernstein control matrices) run solely on Python `>= 3.10` standard library (`fractions.Fraction` + `MVPoly`) via a single pivoted $`P M P^\top = L D L^\top`$ primitive.
- **Lean 4 + Mathlib Formalization** ([`../lean/README.md`](../lean/README.md)): Nine core/engine modules (functional setup, gauge normalization, Gram/Bernstein/Positivstellensatz soundness, `drs_one_step_bound`, `drs_two_step_golden_bound`, `drs_global_sharpness`, `drs_2d_sharpness_ratio`, all three algebraic infinite-tail + three-point terminal induction theorems, and the pure-kernel Bareiss/Bernstein certificate replay engine) compile cleanly with zero `sorry` under `leanprover/lean4:v4.28.0` using only standard axioms (`[propext, Classical.choice, Quot.sound]`). In addition, two complete end-to-end all $`N`$ interval proofs (`drs_bound_interval_1_3_to_2_3` on $`[\frac{1}{3}, \frac{2}{3}]`$ and `drs_bound_interval_2_3_to_7_9` on $`[\frac{2}{3}, \frac{7}{9}]`$) replay all 20 certificates from `01` and `02` via `native_decide` leaf checks.
