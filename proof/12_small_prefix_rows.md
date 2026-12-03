# A single triangular-form bound before star startup

Fix $`0 \lt \lambda\le1/3`$, $`0 \lt \gamma L\le r_*=2\sqrt2-1`$, and use the normalized coordinates of the [small-relaxation proof](09_small_relaxation.md). For $`K=N-1\ge1`$ put $`T=K\lambda`$. We prove the desired bound for every $`T+\lambda\le3`$. Together with the one-step identity and star startup at $`N=\lceil3/\lambda\rceil`$, this covers every horizon. The prefix proof uses one set of polynomials for all $`K`$.

## The quadratic form

For $`1\le i\le K`$, put $`t_i=(i-1)\lambda`$, $`u_i=i\lambda`$, $`H(t)=2+2T-t`$, and $`\rho=64/35`$. Choose

```math
S=(2+2T)(6+T),\qquad n(t)=\tfrac{12}{5}(6+T-3t),\qquad
\theta(t)=n(t)/S,\qquad w(t)=H(t)\theta(t).
```

On $`[0,T]`$, $`\theta`$ is nonincreasing and $`0\le\theta(t)\le\theta(0)\le6/5 \lt 2`$, since $`T\le3`$. These are exactly the weight hypotheses of the [discrete energy inequality](../lean/DrsConjecture/SmallRelaxationBudget.lean). Write $`\theta_i=\theta(t_i)`$ and

```math
\beta_i=2t_i/\rho-2+(1+1/\rho)w(t_i)+(2-\theta_i)\lambda/(2\rho),
\qquad
p_i=2-2\lambda+(2-\lambda-2\rho/(2-\theta_i))u_i .
```

Local dissipation at cap $`\rho`$ applies to every permitted smoothness. At the terminal point the sharp estimate gives $`\kappa(T,r_*)\ge\kappa_0=2T/[5(2+T)]`$. The backward anchor identity and the terminal estimate therefore reduce the claim to positivity of the following form, with $`Q`$ the negative terminal anchor, $`z_i=u_i\theta_i`$, $`B_i=a_i-a_{i+1}`$ and $`D_i=d_i-d_{i+1}`$:

```math
\sum_i i\big(\beta_i\|B_i\|^2+p_i\|D_i\|^2\big)+\kappa_0\|Q\|^2
-\sum_i z_i\left\langle B_i,\ Q+\sum_{j=i}^K (B_j+H(u_j)D_j)\right\rangle .
```

The scalar symmetric matrix $`M`$ of this form has nonpositive off-diagonal entries because $`z_i,H(u_i)\ge0`$. To prove positivity it suffices to exhibit $`v>0`$ with $`Mv>0`$. Indeed, the off-diagonals of $`\mathrm{diag}(v)M\mathrm{diag}(v)`$ are nonpositive and its row sums $`v_i(Mv)_i`$ are positive. Its quadratic form is the sum of the row sums times squared norms and the negatives of its off-diagonals times squared pairwise differences. This argument applies to Hilbert vectors as well as scalars.

## Positive vector and the three row inequalities

For $`s=t/3`$ set

```math
b(t)=\frac{64-103s+41s^2}{64},\qquad
d(t)=\frac{45-82s+45s^2}{64},\qquad q(T)=\frac{97-89T/3}{64}.
```

Choose $`v_{B_i}=b(t_i)`$, $`v_{D_i}=(u_i+\lambda)d(t_i)`$ and $`v_Q=(K+1)q(T)`$. The factor $`u_i+\lambda`$ matches the sum of the first $`i`$ integer weights. To evaluate the rows, write $`J_f(u)=\lambda\sum_{j=1}^{u/\lambda} f(t_j)`$ at the discrete endpoints and use its polynomial continuation. Define

```math
A(u)=\frac{J_{(t+\lambda)n(t)b(t)}(u)}{u(u+\lambda)},\qquad
I(u)=J_{b(t)+H(t+\lambda)(t+2\lambda)d(t)}(u).
```

Here $`A`$ is a polynomial even at $`u=0`$. The replay verifies both sum formulas by their zero initial sums and exact polynomial forward differences. In particular, the sum of the first $`i`$ terms $`z_j b(t_j)`$ is $`i(u_i+\lambda)A(u_i)/S`$.

In a local row write $`t=t_i`$, $`u=t+\lambda`$, $`n=n(t)`$, $`\beta=\beta_i`$ and $`p=p_i`$. The three quantities below are the corresponding components of $`2Mv`$ multiplied by the positive factors $`S/i`$, $`S(2S-n)/[i(u+\lambda)]`$ and $`5(2+T)S\lambda/[T(T+\lambda)]`$, respectively.

```math
\begin{aligned}
R_B &= 2S\beta b(t)-n\,[I(T)-I(t)+(T+\lambda)q(T)]-(u+\lambda)A(u),\\
R_D &= 2S(2S-n)p\,d(t)-H(u)(2S-n)A(u),\\
R_Q &= 4S q(T)-5(2+T)A(T).
\end{aligned}
```

## Exact positivity on one cube

The substitution $`\lambda=x/3`$, $`T=\lambda+(3-2\lambda)y`$, $`t=(T-\lambda)z`$ maps $`[0,1]^3`$ onto the domain $`0\le\lambda\le1/3`$, $`\lambda\le T\le3-\lambda`$, $`0\le t\le T-\lambda`$. Every discrete row is included. Each entry in the last column is the minimum over the tensor Bernstein coefficients on this **whole cube**, at the indicated representation degrees in $`(x,y,z)`$.

| Polynomial | Degrees | Minimum |
|---|---|---|
| $`b`$ | $`(2,2,2)`$ | $`1/32`$ |
| $`d`$ | $`(2,2,2)`$ | $`1/16`$ |
| $`q`$ | $`(1,1,0)`$ | $`1/8`$ |
| $`R_B`$ | $`(6,12,23)`$ | $`11585168869/185027198400`$ |
| $`R_D`$ | $`(8,18,19)`$ | $`1152939061/14053662000`$ |
| $`R_Q`$ | $`(4,4,0)`$ | $`3/4`$ |

The Bernstein basis is nonnegative and sums to one. The first three signs give a positive vector, and the last three prove positivity of all rows, which closes the triangular energy inequality. The degrees used to represent $`R_B,R_D`$ are elevated to obtain positive coefficients. This is a fixed rational calculation independent of $`K`$.

[Exact row and matrix replay](../verifier/small_relaxation.py) · [Lean row proof](../lean/DrsConjecture/SmallPrefixRows.lean)
