# Local obstructions for the over-relaxed DRS potential

Use the paper's normalization $`\gamma=1`$, $`s=w^\star=0`$, $`r=L`$, $`a_k=\nabla f(x_k)`$, $`d_k=x_k-y_k`$, $`b_k=a_{k+1}`$, $`v_k=a_{k+1}-a_k`$. Let $`U_k`$ be the seven-feature potential with the $`2k\lambda F(y_k)`$ backbone and the feature order of [the over-relaxed potential](07_unified_overrelaxation.md), but with $`c_0=(-1/2,-1/8,7/8,-23/8,2,-15/8,17/4)`$ and $`c_1=(0,0,\lambda/2,3/2,-3/8,3/8,0)`$. The quantities tested below are energy increments. A positive increment rules out that descent inequality; the last-iterate objective theorem can still hold.

## A two-dimensional orbit with positive one-step gain

Take $`a=(\alpha,\beta)`$ with $`\alpha>0`$, $`\alpha^2+\beta^2=1`$, and define

```math
f(z)=H_r(\langle a,z\rangle),\quad
H_r(t)=\begin{cases}rt^2/2& |t|\le1/r,\\ |t|-1/(2r)& |t|\ge1/r,\end{cases}
\qquad g=\iota_{\mathbb R\times\{0\}} .
```

Write $`w_k=(z,\beta+e)`$. Choose $`z`$ large enough that the smooth proximal points and the projected points in the two consecutive energies lie on the positive affine branch of $`H_r`$. On this branch

```math
x_k=w_k-a,\quad y_k=(z-2\alpha,0),\quad d_k=(\alpha,e),\quad
w_{k+1}=(z-\lambda\alpha,\beta+(1-\lambda)e).
```

In particular $`a_k=a_{k+1}=a_{k+2}=a`$ and $`v_k=v_{k+1}=0`$. The normal residual flips by the factor $`1-\lambda`$. Substitution into this trial potential $`U_k`$ gives the exact quadratic

```math
U_{k+1}-U_k=-\frac38-\frac{\lambda}{r}
-\frac{\lambda(4k\lambda+7)}4\,\beta e
-k\lambda^2 T_k e^2,\qquad T_k=k\lambda(2-\lambda)-2(\lambda-1).
```

For example, take $`z=32`$ and $`(\alpha,\beta)=(40/401,399/401)`$. The table gives strict rational lower bounds on the jump for three different initial states at each corner.

| $`k`$ | $`e`$ | $`(\lambda,r)=(\varphi,2\sqrt2-1)`$ | $`(\lambda,r)=(81/50,373/204)`$ |
|---:|---:|---:|---:|
| 6 | $`-1/4`$ | $`0.9248`$ | $`0.9464`$ |
| 10 | $`-1/9`$ | $`0.3494`$ | $`0.3610`$ |
| 20 | $`-1/21`$ | $`0.0343`$ | $`0.0424`$ |

Each prescribed $`w_k`$ can occur after $`k-1`$ preceding updates with the same functions. Indeed the full update is $`\operatorname{diag}(1,1-\lambda)w`$ plus a bounded continuous function of $`w`$, since $`\|\nabla f\|\le1`$. For $`\lambda\ne1`$ the linear part is invertible. For each desired output, rearrange the preimage equation as a continuous fixed-point map with bounded image and apply Brouwer on a sufficiently large closed ball. Iterate this argument backwards.

When $`T_k>0`$, maximizing the quadratic in $`e`$ and letting $`\beta\uparrow1`$ yields a necessary condition for any universal descent with the sole correction $`\delta_k\|a_k\|^2`$:

```math
\delta_k-\delta_{k+1}\ \ge\;
\frac{(4k\lambda+7)^2}{64kT_k}-\frac38-\frac{\lambda}{r}.
```

Here $`z`$ may increase as $`\alpha\downarrow0`$. Both gradient norms are one, so a constant gradient correction leaves the jump unchanged. The obstruction already occurs with constant smooth gradients and with both proximal outputs on the same subspace.


[Exact orbit replay](../verifier/concrete_orbits.py) · [Unified replacement](07_unified_overrelaxation.md)
