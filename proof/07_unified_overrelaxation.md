# One potential for the full over-relaxed interval

Use the normalized variables from the main proof, so that $`\gamma=1`$, $`s=w^\star=0`$, $`F(0)=0`$, $`R=\|w_1\|`$, and $`A_k=1+(k-1)\lambda`$. Fix $`1\le\lambda\le81/50`$ and smoothness cap $`\rho=373/204`$. Write $`d_k=x_k-y_k`$, $`b_k=a_{k+1}`$ and $`v_k=a_{k+1}-a_k`$. The same potential on this entire interval gives

```math
R^2\ge V_7,\qquad V_k\ge V_{k+1}\ (k\ge7),\qquad
V_k\ge4A_k F(y_k)\ (k\ge1).
```

## The potential

Let $`u=(\lambda-1)/(81/50-1)`$. In the seven-feature basis

```math
E_k=(2\langle w_{k+1},b_k\rangle,\;2\langle w_{k+1},v_k\rangle,\;
2\langle d_k,b_k\rangle,\;2\langle d_k,v_k\rangle,\;
\|b_k\|^2,\;2\langle b_k,v_k\rangle,\;\|v_k\|^2)
```

use the potential

```math
V_k=\|w_{k+1}\|^2+2k\lambda F(y_k)
+k\lambda[k\lambda+2(1-\lambda)]\|d_k\|^2
+(c_0(u)+kc_1(u))\cdot E_k .
```

Both coefficient vectors interpolate linearly between the following endpoint values.

| Vector | $`u=0`$ | $`u=1`$ |
|---|---|---|
| $`64c_0`$ | $`(-64,0,0,-443,101,-159,1091)`$ | $`(-64,-19,0,-525,149,-109,1760)`$ |
| $`64c_1`$ | $`(0,0,0,139,-26,26,-200)`$ | $`(0,0,0,197,-25,25,-337)`$ |

The first feature has coefficient $`-1`$ for every $`k,\lambda`$, so its contribution together with $`\|w_{k+1}\|^2`$ is $`\|x_{k+1}\|^2-\|b_k\|^2`$. The third feature has coefficient zero. Thus the smooth proximal point supplies the distance term throughout the interval. On the planar affine orbit of the [planar obstruction](05_overrelaxed_local_gain.md), $`v_k=0`$ and $`b_k`$ is constant. The gradient-norm term has an increment independent of the normal residual $`e`$.

## Exact verification and short horizons

The startup certificate is a polynomial identity on $`0\le u\le1`$. The descent and terminal certificates use the same interval and respectively $`k=7+t`$ and $`k=1+t`$ for $`t\ge0`$. Each identity writes its gap as nonnegative interpolation slacks and positive semidefinite quadratic forms. The exact matrix ranks are $`(30,15)`$ for startup, $`(18,10,9,5)`$ for descent and $`(11,6,5,3)`$ for the terminal bound. Chaining at any integer $`N\ge7`$ proves $`4A_N F(y_N)\le R^2`$ on the entire interval, with zero descent steps at $`N=7`$.

| Horizon | Coverage and proof |
|---|---|
| $`N=1`$ | The global one-step identity at $`0 \lt \gamma L\le2\sqrt2-1`$. |
| $`N=2`$ | The [two-step identity](10_two_step_bound.md) covers $`[1,\varphi]`$ at cap $`11/6`$. |
| $`N=3,4,5,6`$ | One rational multiplier family per horizon covers $`[1,81/50]`$ at cap $`373/204`$. |

For the four direct bounds, the half-step representation orders the coordinates as the initial point, $`N`$ smooth gradients, $`N`$ nonsmooth subgradients, and the final smooth gradient at $`y_N`$. The symmetric residual matrix $`M(\lambda)`$ after clearing the positive common denominator satisfies the exact identity

```math
M(\lambda)h_N(\lambda)=0,\qquad h_N(\lambda)=(A_N,0^N,1^N,0),\quad A_N=1+(N-1)\lambda .
```

Since $`A_N>0`$, subtracting $`(z_0/A_N)h_N`$ from any scalar coordinate vector $`z`$ sets its first coordinate to zero and preserves $`z^\top M z`$. It therefore suffices to check the principal submatrix obtained by deleting the initial-point coordinate. This choice matters before taking Bernstein controls. For $`N=4,5,6`$, deleting the first nonsmooth coordinate instead gives an indefinite control matrix for the same multipliers. Both reductions represent the same pointwise positivity question, but their polynomial control matrices differ.

With the initial coordinate deleted, each reduced matrix is quartic in the interval parameter $`u`$. Its five Bernstein control matrices are all positive definite, of order $`2N+1`$ (respectively $`7,9,11,13`$). The nonnegative Bernstein basis proves positivity over the whole interval. The two verifiers check the multiplier signs, function-value balance, kernel identity and control matrices using rational arithmetic.

Both rational caps exceed $`2\sqrt2-1`$. Thus the entire over-relaxed proof uses seven matrix certificates, four for the short horizons and three for the tail. It covers all $`N`$ through $`\varphi`$ and every $`N\ge3`$ through $`81/50`$.

[Certificate bundle](../certificates/02_overrelaxed_1_to_phi.json) · [Exact replay](../verifier/overrelaxed_and_corner.py) · [Lean theorem](../lean/DrsConjecture/Certs/Interval_1_to_phi.lean)
