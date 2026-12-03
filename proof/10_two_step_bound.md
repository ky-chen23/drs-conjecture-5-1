# The two-step bound and its golden-ratio endpoint

Under the hypotheses of the [main theorem](01_main_theorem_and_proof.md), let $`x^\star`$ minimize $`F=f+g`$ and $`w^\star=x^\star+\gamma\nabla f(x^\star)`$. For $`0 \lt \gamma L\le r_*=2\sqrt2-1`$ and $`0 \lt \lambda\le\varphi=(1+\sqrt5)/2`$, the second shadow iterate satisfies

```math
4\gamma(1+\lambda)\big(F(y_2)-F(x^\star)\big)\le\|w_1-w^\star\|^2.
```

On $`[1,\varphi]`$ the proof allows the larger cap $`\gamma L\le11/6`$. For every $`\lambda>\varphi`$ a one-dimensional example violates the bound. Both the positive decomposition and the example exhibit the factor $`D=1+\lambda-\lambda^2`$.

## Interpolation identity

Apply the translation, affine tilt and scaling of the main theorem. In these coordinates $`\gamma=1`$, $`x^\star=w^\star=0`$, $`f(0)=g(0)=0`$, and zero is a gradient of $`f`$ and a subgradient of $`g`$ at zero. Put $`w=w_1`$, $`\ell=\lambda`$, $`h=1+\ell`$, $`j=1+2\ell`$. With $`a=\nabla f(x_1)`$, $`b=\nabla f(x_2)`$, $`c=\nabla f(y_2)`$, the proximal conditions supply $`u\in\partial g(y_1)`$ and $`v\in\partial g(y_2)`$ such that

```math
x_1=w-a,\quad y_1=w-2a-u,\quad w_2=w-\ell(a+u),\quad
x_2=w_2-b,\quad y_2=w_2-2b-v .
```

At the smooth points $`X=(0,x_1,x_2,y_2)`$ with gradients $`d=(0,a,b,c)`$, write

```math
I_{ik}=f(X_i)-f(X_k)-\langle d_k,X_i-X_k\rangle-\frac1{2\rho}\|d_i-d_k\|^2.
```

At $`Y=(0,y_1,y_2)`$ with subgradients $`e=(0,u,v)`$ put $`J_{ik}=g(Y_i)-g(Y_k)-\langle e_k,Y_i-Y_k\rangle`$. Indices start at zero. These slacks are nonnegative by smooth convex interpolation and the subgradient inequality when the normalized smoothness is at most $`\rho`$.

Use the following multipliers $`m_{ik}`$ for $`I_{ik}`$. The table gives their numerators over the common denominator $`2h`$. Omitted entries vanish.

| $`(i,k)`$ | $`0 \lt \ell\le1`$ | $`1\le\ell\le\varphi`$ |
|---|---|---|
| $`(0,1)`$ | $`\ell(4\ell+1)`$ | $`\ell(-\ell^2+9\ell-3)`$ |
| $`(0,2)`$ | $`\ell^2+15\ell+8`$ | $`8j`$ |
| $`(0,3)`$ | $`\ell^2+6\ell+4`$ | $`\ell^3-\ell^2+7\ell+4`$ |
| $`(1,0)`$ | $`2\ell(\ell+3)`$ | $`4h`$ |
| $`(1,2)`$ | $`\ell^2+\ell+6`$ | $`8`$ |
| $`(1,3)`$ | $`\ell^2`$ | $`\ell^3+\ell^2-3\ell+2`$ |
| $`(2,0)`$ | $`4h(1-\ell)`$ | $`0`$ |
| $`(2,1)`$ | $`6h`$ | $`2h(\ell^2-5\ell+7)`$ |
| $`(2,3)`$ | $`2h(3\ell+2)`$ | $`2h(-\ell^2+5\ell+1)`$ |

Use weights $`(p,q,p+\beta,\beta)`$ for $`(J_{01},J_{02},J_{12},J_{21})`$, respectively.

| Range | $`\rho`$ | $`p`$ | $`q`$ | $`\beta`$ |
|---|---|---|---|---|
| $`0 \lt \ell\le1`$ | $`r_*`$ | $`\ell(5\ell+3)/j`$ | $`(3\ell^2+9\ell+4)/j`$ | $`1-\ell`$ |
| $`1\le\ell\le\varphi`$ | $`11/6`$ | $`4\ell h/j`$ | $`4h^2/j`$ | $`0`$ |

All weights are nonnegative on their indicated intervals and agree at $`\ell=1`$. In both cases $`p+q=4h`$. Subtract the weighted slacks from $`\|w\|^2-4hF(y_2)`$ and call the result $`H`$. All function values cancel. Completing the square in $`w`$ gives the center

```math
C=(m_{01}a+m_{02}b+m_{03}c+p u+q v)/2.
```

The remaining form involves $`u,v`$ only through $`z=u-v`$. The following factorizations and minors are obtained by substitution of the displayed iterates. For a symmetric scalar matrix $`M`$, write $`M[\xi]=\sum_{i,k}M_{ik}\langle\xi_i,\xi_k\rangle`$. Thus a scalar positive semidefinite matrix gives a nonnegative form on any real Hilbert space.

## Over-relaxation and the vanishing square

For $`1\le\ell\le\varphi`$ the residual is

```math
H=\|w-C\|^2+\underbrace{\frac{4\ell hD}{j^2}}_{\kappa}
\left\|z+\frac{j}{8}(a-c)\right\|^2+M[a,b,c].
```

In particular the mixed term involving $`z`$ has the same factor $`D`$ as its diagonal coefficient. This form of the identity holds at $`\ell=\varphi`$ without dividing by $`\kappa`$. To check $`M\succ0`$, put $`t=\ell-1`$. The three leading principal minors have numerators listed below in ascending powers of $`t`$.

| Order | Denominator | Numerator coefficients |
|---|---|---|
| 1 | $`176h^2`$ | $`2149,380,650,387,-84,44`$ |
| 2 | $`484h^2`$ | $`14026,1583,-3475,122,-58,-60,-25`$ |
| 3 | $`5324h`$ | $`839,14051,-5706,-1174,-2294,-1655,-300`$ |

On $`0\le t\le1`$ these numerators are at least $`2065`$, $`10408`$, and $`839+2922t`$, respectively, by bounding each negative power term using $`t^k\le1`$ or $`t^k\le t`$. Sylvester's criterion gives $`M\succ0`$. Since $`D\ge0`$ through $`\varphi`$, every term of $`H`$ is nonnegative there.

## Under-relaxation at the sharp smoothness cap

For $`0 \lt \ell\le1`$ the reverse subgradient slack has weight $`1-\ell`$. With the left-hand weights, $`H=\|w-C\|^2+B[a,b,c,z]`$. Let $`s=1/r_*=(1+2\sqrt2)/7`$, so $`7s^2-2s-1=0`$ and $`6/11 \lt s \lt 11/20`$. Write the leading minors of $`B`$ as $`\ell^{e_i}P_i(\ell,s)/d_i`$, reducing the coefficients of $`P_i`$ to affine functions of $`s`$ using its quadratic equation. The last column is the smallest Bernstein coefficient of $`P_i`$ on $`0\le\ell\le1`$, minimized over both rational endpoints for $`s`$ *after* reduction.

| $`i`$ | $`e_i`$ | $`d_i`$ | Degree in $`\ell`$ | Minimum |
|---|---|---|---|---|
| 1 | 0 | $`16h^2`$ | 4 | $`816/11`$ |
| 2 | 0 | $`16h^2`$ | 5 | $`12480/77`$ |
| 3 | 1 | $`8h`$ | 4 | $`13808/539`$ |
| 4 | 1 | $`32h^2j^2`$ | 8 | $`43968/539`$ |

Each Bernstein coefficient is affine in $`s`$ after reduction, hence positive at the true $`s`$. The Bernstein basis is nonnegative and sums to one. All four minors are therefore positive for $`\ell>0`$, including arbitrarily small $`\ell`$. This proves $`B\succ0`$ and completes the bound.

## Sharpness in the relaxation parameter

Take $`\gamma=1`$, $`w_1=1`$, $`f=0`$, and $`g(x)=\max\{x,-b_0x\}`$ on the real line, where $`b_0=(\ell-1)/2>0`$. Then $`x^\star=0`$, $`y_1=0`$, $`w_2=-2b_0`$ and $`y_2=-b_0`$. The excess over the claimed normalized bound is

```math
4(1+\ell)g(y_2)-1=(1+\ell)(\ell-1)^2-1=-\ell D.
```

It vanishes at $`\varphi`$ and is positive for every $`\ell>\varphi`$. Thus the two-step horizon already forces the relaxation endpoint.

[Exact two-step replay](../verifier/two_step.py) · [Lean proof](../lean/DrsConjecture/TwoStep.lean) · [Endpoint counterexamples](../lean/DrsConjecture/Sharpness.lean)
