# A direct last-iterate bound for constant-relaxation proximal point

Let $`\gamma>0`$, let $`s`$ minimize the proper closed convex function $`g`$ on a real Hilbert space, and set $`y_i=\mathrm{prox}_{\gamma g}(w_i)`$ and $`w_{i+1}=w_i-\lambda(w_i-y_i)`$. Then

```math
4\gamma[1+(N-1)\lambda]\,[g(y_N)-g(s)]\le\|w_1-s\|^2.
```

This holds for every $`N\ge1`$ and $`0 \lt \lambda\le\varphi=(1+\sqrt5)/2`$. For every $`N\ge3`$ the proof below also covers $`0 \lt \lambda\le13/8`$. The one-dimensional absolute-value example attains equality at each horizon, and a two-step example violates the bound for every $`\lambda>\varphi`$. Both examples are in [the sharpness notes](02_tightness_and_obstacles.md). The argument below uses adjacent subgradient inequalities and a scalar concavity bound for the rows of a tridiagonal matrix. Wang, Ma, Yang and Zhou prove the sharp objective bound for constant relaxation through $`\sqrt2`$. [Journal article](https://doi.org/10.1287/ijoo.2025.0075)

## Weights and residual differences

Translate $`s`$ to zero. Put $`h_i=\gamma[g(y_i)-g(0)]`$, $`w=w_1`$, $`u_i=w_i-y_i`$ and $`S=4[1+(N-1)\lambda]`$. Then $`u_i\in\gamma\partial g(y_i)`$ and $`y_i=w-\lambda\sum_{j \lt i}u_j-u_i`$. For $`1\le i \lt N`$, set

```math
D_i=1+(2N-1-i)\lambda,\qquad b_i=\frac{S i\lambda}{D_i}.
```

Set $`b_0=0`$, $`b_N=S`$ and $`p_i=b_i-b_{i-1}`$. These weights are positive for $`\lambda>0`$ since $`i/D_i`$ increases and $`(N-1)\lambda \lt D_{N-1}`$. Sum the inequalities

```math
h_i\le\langle u_i,y_i\rangle\quad(1\le i\le N),\qquad
h_{i+1}-h_i\le\langle u_{i+1},y_{i+1}-y_i\rangle\quad(1\le i \lt N)
```

with weights $`p_i`$ and $`b_i`$, respectively. The left side telescopes to $`Sh_N`$. To see the structure of the right side, complete the square in $`w`$ and use differences $`d_i=u_i-u_{i+1}`$ for $`i \lt N`$, with $`d_N=u_N`$. Thus $`u_i=\sum_{j=i}^N d_j`$. The resulting bound is

```math
\|w\|^2-Sh_N\ \ge\ \left\|w-\tfrac12\sum_i p_i u_i\right\|^2
+\sum_{i,j=1}^N H_{ij}\langle d_i,d_j\rangle .
```

Here is the entry calculation. Before subtracting the square of $`\sum p_i u_i/2`$, the residual in the $`u_i`$ is

```math
\sum_i p_i\left(\|u_i\|^2+\lambda\sum_{j \lt i}\langle u_i,u_j\rangle\right)
+\sum_{i \lt N} b_i\left(\|u_{i+1}\|^2+(\lambda-1)\langle u_i,u_{i+1}\rangle\right).
```

Write $`e_i(k)=\mathbf{1}_{k\le i}`$ and $`a_i=1+(i-1)\lambda`$. At $`u=e_i`$ the displayed form has value $`a_i b_i`$ by $`\sum_{k\le i}(k-1)p_k+\sum_{k \lt i}b_k=(i-1)b_i`$. For $`i \lt j`$ its mixed coefficient between $`e_i`$ and $`e_j-e_i`$ is $`i\lambda(b_j-b_i)+(\lambda-1)b_i`$. The first term sums all pairs across the cut at $`i`$, and the adjacent term crosses the cut only once. Subtracting the completed square gives

```math
H_{ii}=a_i b_i-b_i^2/4,\qquad
2H_{ij}=a_i b_i+i\lambda b_j-b_i b_j/2\quad(i \lt j).
```

In particular $`H_{NN}=0`$. The equations $`H_{iN}=0`$ give precisely the weights $`b_i`$ above, since $`S/2-a_i=D_i`$. This explains why the common residual direction disappears. For $`i \lt N`$ write

```math
A_i=i a_i,\qquad C_i=D_i-i\lambda,\qquad E_i=(\lambda-1)iD_i.
```

Substitution in the remaining entries gives $`2D_iD_j H_{ij}=S\lambda(G_{ij}-\mathbf{1}_{i=j}E_i)`$, where $`G_{ij}=A_{\min(i,j)}C_{\max(i,j)}`$. It suffices to show $`G-\mathrm{diag}(E_i)\succeq0`$. Scalar matrix positivity gives the same quadratic-form inequality for Hilbert-space vectors by restricting to their finite-dimensional span.

## A tridiagonal inverse

Write $`m=N-1`$, $`A_0=0`$, $`C_0=1+(2N-1)\lambda`$, and $`\Delta_i=A_i C_{i-1}-A_{i-1}C_i`$. For $`1\le i\le m`$, $`C_i>0`$ and $`\Delta_i>0`$ since $`A_i`$ increases and $`C_i`$ decreases. Indeed, with $`r_i=A_i/C_i`$ and $`r_0=0`$,

```math
\frac{G_{ij}}{C_iC_j}=\sum_{k\le\min(i,j)}(r_k-r_{k-1}).
```

This factors the scaled matrix as a lower triangular matrix of ones times a positive diagonal times its transpose. Its inverse uses first differences. In particular $`G`$ is positive definite and $`G^{-1}`$ has superdiagonal $`-1/\Delta_{i+1}`$ and diagonal

```math
\frac{C_{i-1}}{C_i\Delta_i}+
\mathbf{1}_{i \lt m}\frac{C_{i+1}}{C_i\Delta_{i+1}},
```

where the second term is omitted on the last row. For $`0 \lt \lambda\le1`$, $`E_i\le0`$ and this proves the claim directly.

## A scalar row bound for all $`N\ge4`$

For $`1 \lt \lambda\le13/8`$ let $`\tau=1-1/\lambda\in(0,5/13]`$. Divide $`A_i,C_i,D_i`$ by $`\lambda`$ and $`G,E_i,\Delta_i`$ by $`\lambda^2`$. The scaled quantities are

```math
\bar A_i=i(i-\tau),\quad c_i=2N-2i-\tau,\quad \bar D_i=2N-i-\tau,\quad
\bar E_i=\tau i\bar D_i,\quad \delta_i=\bar A_i c_{i-1}-\bar A_{i-1}c_i.
```

Write $`K=G/\lambda^2`$ and $`F=\mathrm{diag}(\bar E_i)`$. Since $`K,F`$ are positive definite, $`K\succeq F`$ is equivalent to $`F^{-1}-K^{-1}\succeq0`$. Symmetric diagonal dominance proves the latter if $`\bar E_i\sum_j|(K^{-1})_{ij}|\le1`$ in each row.

The inverse formula above uses $`c_{i-1}=c_i+2`$ and $`\delta_{i+1}-\delta_i=2c_i`$. In a row with a right neighbor, adding its diagonal and absolute off-diagonal entries gives

```math
\sum_j |(K^{-1})_{ij}|=
\frac{k}{\delta_i}+\frac{2}{\delta_{i+1}}+\frac{4}{\delta_i\delta_{i+1}},
\qquad k=\begin{cases}1&i=1,\\2&i>1.\end{cases}
```

This is also an upper bound on the last row. Extend $`\bar A_i,c_i`$ by their formulas to $`i=m+1`$. Including the right-hand terms adds $`(c_m+c_{m+1})/(c_m\delta_{m+1})>0`$, since $`c_m=2-\tau`$, $`c_{m+1}=-\tau`$, and $`\delta_{m+1}=\delta_m+2c_m>0`$.

Put $`t=i/\bar D_i\in(0,1)`$. The identity $`\delta_i=(2i-1-\tau)\bar D_i+i(1-\tau)`$ gives

```math
p=\delta_i/\bar D_i=2i-1-\tau+(1-\tau)t,\qquad
q=\delta_{i+1}/\bar D_i=2i+1-\tau-(1+\tau)t .
```

After multiplying the row bound by $`\bar E_i`$, it suffices to bound $`\tau i(k/p+2/q)+4\tau t/(pq)`$ by one. For fixed $`i,t`$, both $`p,q`$ are positive and decrease with $`\tau`$ throughout $`[0,5/13]`$. Thus use $`\tau=5/13`$ in this expression, keeping $`t`$ fixed. The margin multiplied by $`169pq`$ becomes

```math
B(t)=169\,[pq-\tau i(kq+2p)-4\tau t],\qquad \tau=5/13 .
```

The quadratic coefficient is $`-144`$, so the minimum on a closed interval occurs at an endpoint. Three bounds cover all rows.

* For $`i=1`$, $`t\le13/86`$ since $`N\ge4`$. Here $`B(t)=(1+t)(22-144t)>0`$, as $`13/86 \lt 11/72`$.
* For $`i=2`$, $`t\le26/73 \lt 1/2`$. Here $`B(t)=160-192t-144t^2`$, with $`B(0)=160`$ and $`B(1/2)=28`$.
* For $`i=3+j`$, $`j\ge0`$, use the full interval $`[0,1]`$. The endpoint values are $`B(0)=156j^2+776j+780`$ and $`B(1)=156j^2+616j+284`$.

This proves positive definiteness through the closed endpoint $`13/8`$. The optional command `python -B -m verifier.rppa_adjacent` checks the original row margins directly by exact polynomial expansion. [Coefficient check](../verifier/rppa_adjacent.py)

## Small horizons and sharpness

For $`N=1`$ the remaining square is $`\|w-2u_1\|^2`$. For $`N=2`$ the single residual coefficient has the sign of $`1+\lambda-\lambda^2`$. For $`N=3`$ the two-by-two matrix after scaling the differences is quadratic in $`\lambda`$ with leading coefficient $`-2I`$. At $`\lambda=0`$ its leading entry and determinant are $`1`$ and $`7/4`$. At $`\lambda=13/8`$ they are $`19/32`$ and $`193/1024`$. Matrix concavity therefore gives positivity throughout this interval. The explicit two- and three-step square completions appear in [the sharpness notes](02_tightness_and_obstacles.md). Together these cases give the stated sharp objective bound.

## An upper bound on the admissible relaxation after two steps

Fix $`N\ge2`$ and $`\lambda>1`$. On the real line take $`\gamma=w_1=1`$, $`s=0`$, and

```math
g(z)=\max\{z,-bz\},\qquad b=\frac{\lambda-1}{2[1+(N-2)\lambda]}.
```

The first proximal point is $`y_1=0`$ since $`1\in\partial g(0)`$. Thus $`w_2=1-\lambda`$. For $`2\le j\le N`$ the candidate points

```math
w_j=1-\lambda+(j-2)\lambda b,\qquad y_j=w_j+b
```

satisfy $`y_j\le y_N=-(\lambda-1)/2 \lt 0`$. Their subgradient is $`-b`$, so both the proximal condition and the relaxed update hold. The resulting ratio of $`g(y_N)`$ to the claimed bound is

```math
R_N(\lambda)=\frac{[1+(N-1)\lambda]\,(\lambda-1)^2}{1+(N-2)\lambda}.
```

It exceeds one exactly when $`(N-1)\lambda^2+(3-2N)\lambda-1>0`$. For $`N=2`$ this recovers $`\varphi`$. For $`N=3`$ it gives a counterexample for every $`\lambda>(3+\sqrt{17})/4`$.

Let $`\Lambda_{\ge3}`$ be the supremum of $`\lambda_0`$ such that the bound holds for every $`0 \lt \lambda\le \lambda_0`$ and every $`N\ge3`$. Consequently

```math
\frac{13}{8}\le\Lambda_{\ge3}\le\frac{3+\sqrt{17}}4.
```

At $`N=3`$, $`\lambda=5/3`$, the adjacent-inequality matrix has determinant $`-32/81`$, while this example has ratio $`13/18`$. Neither test settles that parameter.

For comparison with constant schedules, Chikhi's Theorems 1 and 2 give the exact proximal objective gap for a positive $`s`$-composable schedule and prove composability at the constant choice $`h_n`$ satisfying $`(h_n-1)^n(1+nh_n)=1`$. With the indexing here, $`n=N-1`$ relaxed updates precede the terminal proximal point. The interval bound above quantifies over every fixed $`\lambda`$ in the stated range. [Chikhi, Sections 2–3](https://arxiv.org/html/2609.13765v2#S3)
