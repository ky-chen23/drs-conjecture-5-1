# Small relaxation: a dimension-independent star certificate and shifted descent

Fix $`0 \lt \lambda\le1/3`$ and $`\gamma L\le r_*=2\sqrt2-1`$. Use the normalized coordinates, unshifted energy $`E_i`$, and shifted energy $`W_i=E_i-(i-2)\lambda\|a_i\|^2/\rho`$ of [the main proof, Section 4](01_main_theorem_and_proof.md), with $`\rho=64/35>r_*`$. Set $`n=\lceil3/\lambda\rceil`$. The prefix ends at $`N \lt n`$, equivalently $`N\lambda \lt 3`$. Startup at $`N=n`$ is followed by the existing descent for $`i\lambda\ge3`$ and the shifted terminal bound at $`(N-1)\lambda\ge3-\lambda>1`$. The global one-step identity supplies $`N=1`$.

## Star startup for all dimensions

Write $`k=n-1`$, $`m_i=k-i`$ for $`0\le i \lt k`$, and $`\ell=\lambda`$. Then $`k\ge8`$ and $`3/(k+1)\le\ell\le\min(3/k,1/3)`$. The star identity subtracts nonnegative interpolation slacks from $`R^2-W_n`$. Its matrix is the one constructed by `_star_scaled_residual`. Divide the returned matrix by the positive scalar $`\ell`$. For this calculation number the steps from zero. Use coordinates $`z_i=d_i-d_k`$, $`a=a_k`$, $`h_i=a_i-a`$, and $`Z_i=\sum_{j=i}^{k-1}z_j`$. With $`C=k/\rho-1/\ell`$ and $`b_i=2(i+1/\ell)/m_i`$, collecting the coefficients of the quadratic form gives

```math
\begin{aligned}
&\sum_i \left[\frac{2C}{m_i}h_i^2+
 2h_i\left(\frac a\rho+\frac{Z_i}{m_i}\right)\right]
 +\frac{2k-1}{\rho}a^2+2a\sum_i z_i\\
&\qquad+\sum_i\left[(2-\ell+b_i)z_i^2-\ell b_i z_i Z_i\right].
\end{aligned}
```

For example, the two directed smooth multipliers at $`i`$ are $`2i/m_i`$ and $`2+2i/m_i`$; both nonsmooth multipliers exceed their smooth counterparts by $`2/(m_i\ell)`$. Substituting $`x_i-x_k=\ell Z_i-h_i`$ after setting the common $`d_k`$ direction to zero gives the displayed cross terms. These scalar quadratic identities extend to Hilbert vectors via their Gram matrix.

Eliminating the $`h_i`$ subtracts $`\sum_i m_i(a/\rho+Z_i/m_i)^2/(2C)`$. The remaining pivot for $`a`$ is

```math
A=(2k-1)/\rho-k(k+1)/(4C\rho^2),\qquad p_i=1-(i+1)/(2C\rho).
```

Eliminating $`a`$ subtracts $`(\sum_i p_i z_i)^2/A`$. Call the resulting matrix $`S`$. For $`i \lt j`$ its entry is

```math
S_{ij}=-\ell b_i/2-\frac1{2C}\sum_{s=0}^i\frac1{m_s}-p_i p_j/A .
```

Let $`x=1/k`$, $`L=k\ell`$, $`D=1-\rho/L`$, $`a_0=A/k`$, and $`w=m_i/k`$. Here $`C=kD/\rho`$, $`p_i=1-(1+x-w)/(2D)`$, and $`a_0=[2-x-(1+x)/(4D)]/\rho`$. The scalar sign checks below give $`D,a_0>0`$ and

```math
a_0>(1-x/(2D))(1/(2D)-1).
```

Indeed $`D\ge 1-3\rho/8>1/8`$, $`D \lt 1/2`$, and $`x\le1/8`$. Thus the right side bounds $`-p_i p_j`$ whenever the signs differ. Since $`\ell b_i/2=(1+i\ell)/m_i\ge1/k`$, every off-diagonal entry of $`S`$ is negative.

Use the **same quadratic witness** $`v_i=w(1-3w/4)>0`$ for all $`k`$. Its factor $`w`$ cancels the denominator $`m_i`$ in $`b_i v_i`$. Also $`(\sum_{j=i}^{k-1}v_j)/m_i`$ is a quadratic polynomial. Consequently $`(Sv)_i`$ can be summed without harmonic numbers. For an explicit formula set $`c=3/4`$, $`q=1+x-w`$, $`g=1+1/L`$, $`h(s)=(s+x)/2-c(s+x)(2s+x)/6`$. Write $`\langle f\rangle_{w:1}`$ for the arithmetic mean on $`w,w+x,\ldots,1`$, and $`K=\langle p(s)s(1-cs)\rangle_{x:1}`$, with $`p(s)=1-(1+x-s)/(2D)`$. The row action is

```math
\begin{aligned}
(Sv)_i={}&(2g-Lxw)(1-cw)-L(g-w)h(w)\\
&-Lq\langle(g-s)(1-cs)\rangle_{w:1}
-\frac{\rho q}{2D}\langle h(s)\rangle_{w:1}-p(w)K/a_0 .
\end{aligned}
```

Only three moments enter. On $`w,\ldots,1`$ the first two are $`(1+w)/2`$ and $`(1+w+w^2)/3+x(1-w)/6`$. On $`x,\ldots,1`$ the third is $`(1+x)^2/4`$.

**Exact positivity on the full parameter set.** For $`k\ge9`$ substitute $`x=u/9`$, $`w=x+(1-x)y`$, $`L=3(1+xt)/(1+x)`$, with $`(u,y,t)\in[0,1]^3`$. For $`k=8`$ use $`x=1/8,t=0`$: this is exactly $`\ell=1/3`$. Put $`U=1+x`$, $`V=3(1+xt)`$, $`d=V-\rho U`$, and $`P=4(2-x)d-(1+x)V`$. Thus $`a_0=P/(4\rho d)`$. Multiply the off-diagonal test gap by $`4\rho d^2`$ and the row action by $`2VU dP`$. The table gives the least Bernstein coefficient of each resulting scalar polynomial, including the two pivot checks.

| Domain | $`d`$ | $`P`$ | Scaled off-diagonal test gap | Scaled $`(Sv)_i`$ |
|---|---:|---:|---:|---:|
| $`k\ge9`$ | $`61/63`$ | $`2258/567`$ | $`923038/1250235`$ | $`1213557200/546852789`$ |
| $`k=8`$ | $`33/35`$ | $`207/56`$ | $`139617/343000`$ | $`141046191/70246400`$ |

The Bernstein basis is nonnegative and sums to one, so $`Sv>0`$. The symmetric matrix $`\mathrm{diag}(v)S\mathrm{diag}(v)`$ has negative off-diagonals and row sums $`v_i(Sv)_i>0`$. Its quadratic form is the sum of these row sums times the coordinate squares and $`-v_iS_{ij}v_j`$ times the squared pairwise differences for $`i \lt j`$. This proves positive definiteness. Restoring both positive pivots proves the star startup for every $`n`$, including arbitrarily small $`\lambda`$.

## Prefix and shifted descent

The [triangular row proof](12_small_prefix_rows.md) gives the bound whenever $`N\lambda\le3`$ and $`N\ge2`$. From $`n`$ onward, $`i\lambda\ge3`$ gives shifted descent by concavity of the two-by-two determinant in $`1/i`$. The terminal bound applies since $`(N-1)\lambda\ge3-\lambda>1`$. Together these cover the full interval down to arbitrarily small positive relaxation. [Exact replay](../verifier/small_relaxation.py) · [Star proof](../lean/DrsConjecture/SmallStarAnalytic.lean) · [Tail determinant](../lean/DrsConjecture/TailDeterminant.lean)
