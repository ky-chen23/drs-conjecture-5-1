# One under-relaxed potential from step eight on $`[1/3,1]`$

For every $`1/3\le\lambda\le1`$ and $`0 \lt \gamma L\le 2\sqrt2-1`$, the last-iterate bound of the [main theorem](01_main_theorem_and_proof.md) follows at every horizon from five direct certificates, three potential certificates, and the explicit one- and two-step proofs. All eight certificates use the full interval.

## Potential and chaining

Use the main theorem's normalization $`\gamma=1`$, $`x^\star=w^\star=0`$, $`f(0)=g(0)=0`$. Write $`R=\|w_1\|`$, $`A_k=1+(k-1)\lambda`$, $`d_k=x_k-y_k`$, $`b_k=\nabla f(x_{k+1})`$ and $`v_k=b_k-\nabla f(x_k)`$. In the feature order

```math
E_k=(2\langle w_{k+1},b_k\rangle,\ 2\langle w_{k+1},v_k\rangle,\;
2\langle d_k,b_k\rangle,\ 2\langle d_k,v_k\rangle,\;
\|b_k\|^2,\ 2\langle b_k,v_k\rangle,\ \|v_k\|^2),
```

take $`\alpha=5/16`$ and set

```math
\begin{aligned}
W_k={}&\|w_{k+1}\|^2+k\lambda[k\lambda+2(1-\lambda)]\|d_k\|^2\\
&+2k[(\lambda-\alpha)f(x_k)+\alpha f(x_{k+1})+\lambda g(y_k)]
+(c_0(\lambda)+k c_1(\lambda))\cdot E_k .
\end{aligned}
```

The two rows below give all coefficients, written with common denominators.

```math
\begin{aligned}
128c_0={}&(-36,\ 8-24\lambda,\ 184\lambda,\ -520\lambda,\;
                 4+360\lambda,\ -2-498\lambda,\ 263+459\lambda),\\
64c_1={}&(0,\ 0,\ 2\lambda,\ 110\lambda,\;
                1-36\lambda,\ 19+36\lambda,\ 232-123\lambda).
\end{aligned}
```

The smooth-value redistribution stays positive even at the left endpoint, where $`\lambda-\alpha=1/48`$. It also enters the quadratic correction. The coefficient of $`2k\langle d_k,b_k\rangle`$ is $`\lambda(-9/32+\alpha)=\lambda/32`$, and the fifth and sixth entries of $`c_1`$ sum to $`\alpha`$ for every $`\lambda`$. Thus the same choice of redistribution applies across the former cut at $`2/3`$.

At the rational cap $`\rho=373/204>2\sqrt2-1`$, the three polynomial identities decompose the following gaps into weighted interpolation slacks and positive semidefinite quadratic forms. Set $`s=(3\lambda-1)/2`$; the last two identities use $`k=8+t`$.

| Gap | Polynomial domain | Exact Gram ranks |
|---|---|---|
| $`R^2-W_8`$ | $`0\le s\le1`$ | $`32,16`$ |
| $`W_k-W_{k+1}`$ | $`0\le s\le1,\ t\ge0`$ | $`12,6,6,3`$ |
| $`W_k-4A_kF(y_k)`$ | $`0\le s\le1,\ t\ge0`$ | $`11,6,5,3`$ |

For each integer $`N\ge8`$, apply startup, then $`N-8`$ descents, then the terminal inequality at $`k=N`$. This gives $`4A_NF(y_N)\le R^2`$, including $`N=8`$.

## Short horizons

The global one-step identity covers $`N=1`$. The under-relaxed branch of the [two-step decomposition](10_two_step_bound.md) covers $`N=2`$ up to the sharp stepsize cap. For each of $`N=3,4,5,6,7`$ the bundle gives one rational interpolation multiplier family in $`\lambda`$ at cap $`373/204`$.

For each direct family, clearing a strictly positive denominator gives nonnegative multiplier polynomials and a residual quadratic form. Both replays check function-value balance and the equality kernel $`(A_N,0^N,1^N,0)`$. Since $`A_N>0`$, the initial-point coordinate can be eliminated as in the [over-relaxed short-horizon proof](07_unified_overrelaxation.md). Exact Bernstein control matrices certify the reduced form throughout $`[1/3,1]`$.

[Certificate bundle](../certificates/01_underrelaxed_1_3_to_1.json) · [Exact replay](../verifier/underrelaxed_mid_and_gap.py) · [Lean theorem](../lean/DrsConjecture/Certs/Interval_1_3_to_1.lean)
