"""Exact rational envelopes & variational star-startup covering 0 < lambda <= 1/3 up to r_* = 2*sqrt(2)-1.

Uses ONLY Python standard library exact arithmetic (fractions.Fraction, math.floor, math.isqrt)
and exact rational pivoted LDL^T. Zero external dependencies.
"""
from __future__ import annotations

from fractions import Fraction as Q
from math import floor, isqrt

from verifier.pure_poly import (
    QSqrt2,
    mv_vars,
    p_add,
    p_bernstein_unit,
    p_deriv,
    p_eval,
    p_exact_div,
    p_mul,
    p_scale,
    p_sub,
    p_trim,
)
from verifier.rational_core import pivoted_ldlt_psd, require


def upper(x: Q) -> Q:
    """Exact upward rounding onto grid 10^-8: returns y >= x."""
    grid = 10**8
    res = Q(-(-x.numerator * grid // x.denominator), grid)
    require(res >= x, "upper() rounding invariant violated")
    return res


def upper_sqrt(x: Q) -> Q:
    """Exact upward rational enclosure of sqrt(x): returns y with y^2 > x >= 0."""
    require(x >= 0, "upper_sqrt() negative input")
    grid = 10**8
    res = Q(isqrt(floor(x * grid**2)) + 1, grid)
    require(res * res >= x, "upper_sqrt() enclosure invariant violated")
    return res


def kappa_expr(t: Q, r: Q) -> Q:
    num = t**3 + (10 - 2 * r) * t * t + 2 * (11 - 3 * r - r * r) * t + 2 * (8 - (1 + r) ** 2)
    den = t**3 + (10 + r) * t * t + (22 + 4 * r) * t + 14 + 4 * r
    return num / den


def _kappa_t_polys(r: Q) -> tuple[list[Q], list[Q]]:
    num = [2 * (8 - (1 + r) ** 2), 2 * (11 - 3 * r - r * r), 10 - 2 * r, Q(1)]
    den = [14 + 4 * r, 22 + 4 * r, 10 + r, Q(1)]
    return num, den


def _verify_kappa_t_increasing(r: Q) -> None:
    num, den = _kappa_t_polys(r)
    d_num = p_sub(p_mul(p_deriv(num), den), p_mul(num, p_deriv(den)))
    require(min(d_num) > 0 and min(den) > 0, f"kappa monotonicity in t failed at r={r}")


def _verify_kappa_exact_r_star_and_dr() -> None:
    """Verify 5*(2+t)*kappa(t, r_*) >= 2*t over Q(sqrt(2))[t] and -d/dr kappa(t, r) > 0 on t, r > 0."""
    star = QSqrt2(Q(-1), Q(2))
    # kappa(t, star) constant term 2*(8 - (1 + star)^2) == 0
    num = [
        QSqrt2(0, 0),
        2 * (11 - 3 * star - star * star),
        10 - 2 * star,
        QSqrt2(1, 0),
    ]
    den = [
        14 + 4 * star,
        22 + 4 * star,
        10 + star,
        QSqrt2(1, 0),
    ]
    require(all(c.is_pos() for c in den), "Denominator of kappa(t, r_*) not positive")
    # Check polynomial P(t) = 5*(2+t)*num(t) - 2*t*den(t) has all coefficients > 0 in Q(sqrt(2))
    p = [QSqrt2(0, 0) for _ in range(5)]
    for i, c in enumerate(num):
        p[i] = p[i] + 10 * c
        p[i + 1] = p[i + 1] + 5 * c
    for i, c in enumerate(den):
        p[i + 1] = p[i + 1] - 2 * c
    require(all(c.is_pos() for c in p if c != 0) and any(c != 0 for c in p),
            "Exact r_* terminal inequality 5*(2+t)*kappa(t, r_*) >= 2*t failed")

    # Check -d/dr kappa(t, r) > 0 for all t > 0, r > 0 via bivariate MVPoly
    t_s, r_s = mv_vars(2)
    num_mv = t_s**3 + (10 - 2 * r_s) * t_s**2 + 2 * (11 - 3 * r_s - r_s**2) * t_s + 2 * (8 - (1 + r_s) ** 2)
    den_mv = t_s**3 + (10 + r_s) * t_s**2 + (22 + 4 * r_s) * t_s + 14 + 4 * r_s
    neg_dr_num = -(num_mv.diff(1) * den_mv - num_mv * den_mv.diff(1))
    require(bool(neg_dr_num.terms) and all(c > 0 for c in neg_dr_num.terms.values()),
            "d/dr kappa(t, r) < 0 check failed")
    require(all(c > 0 for c in den_mv.terms.values()), "kappa denominator bivariate positivity failed")


def knots(stop: Q, ratio: Q, scale: int) -> list[Q]:
    vals = [Q(0)]
    while vals[-1] < stop:
        vals.append(min(stop, (int(vals[-1] * ratio * scale) + 1) * Q(1, scale)))
    return vals


def verify_endpoint_envelope(r: Q = Q(11, 6), limit: Q = Q(1, 64)) -> dict:
    """Verify uniform integral envelope < 1 for lambda in (0, 1/64] up to r_* <= 11/6."""
    require((1 + r) ** 2 > 8, "Endpoint envelope cap r must exceed r_*")
    _verify_kappa_exact_r_star_and_dr()
    _verify_kappa_t_increasing(r)

    c, tau = 3 * r / (1 + r), 3 * r / 2

    def cap(u: Q) -> Q:
        x = min(u, limit)
        z = min(tau, max(Q(0), u - limit))
        area = x * x / 2 + limit * x + z * z / 2 + 2 * limit * z
        area -= 2 * (z**3 / 3 + limit * z * z) / tau
        area += (z**4 / 4 + 2 * limit * z**3 / 3) / tau**2
        return min(c * c * area, c * c * u * (u + limit) / 2)

    def density(a: Q, b: Q) -> Q:
        bound = c * c * (b + 2 * limit) / 2
        return min(bound, cap(b + limit) / a) if a else bound

    horizon = knots(Q(128), Q(65, 64), 256)
    mesh = sorted(set(knots(Q(1024), Q(129, 128), 512) + horizon))
    cells = [(a, b, upper(density(a, b))) for a, b in zip(mesh, mesh[1:])]
    global_density = max(obj[2] for obj in cells)
    require(density(mesh[-1], mesh[-1] + limit) <= global_density, "Tail density bound failed")

    worst = Q(0)
    for left, right in zip(horizon, horizon[1:] + [None]):
        theta = c / 2 if 2 + 2 * left < tau else c / (2 + left)
        slope = 2 - limit - 2 * r / (2 - theta)
        denom = 2 + 2 * left - min(tau, left)
        end = right if right is not None else mesh[-1]
        sb = sd = Q(0)
        for a, b, dens in cells:
            if a >= end:
                break
            p = 2 - 2 * limit + slope * (a if slope >= 0 else min(b + limit, end))
            require(p > 0, f"Nonpositive dissipation weight p at ({left}, {a})")
            sb = upper(sb + (b - a) * dens)
            sd = upper(sd + (b - a) * dens / p)
        if right is None:
            require(slope > 0, "Asymptotic slope must be positive")
            sd += cap(end) / (slope * end)
            root = upper_sqrt(global_density * left) / denom
        else:
            root = upper_sqrt(sb) / denom

        cap_per_t = global_density if right is None else min(global_density, c * c * (right + limit) / 2)
        terminal = Q(5, 8) * cap_per_t * (2 + left) / denom**2
        if kappa_expr(left, r) > 0:
            terminal = min(terminal, cap(end) / (4 * kappa_expr(left, r) * denom**2))
        total = upper(root + terminal + sd / 4)
        # Clipping the short-time taper retains at least 24/25 of the dissipation.
        require(total < Q(24, 25), f"Endpoint budget exceeds the taper margin at {left}: {total}")
        worst = max(worst, total)

    return {
        "interval": f"(0, {limit}]",
        "gamma_L_max": "2*sqrt(2) - 1 (dissipation at 11/6, terminal at exact r_*)",
        "time_cells": len(horizon),
        "worst_upper_bound": str(worst),
    }


def triangular_budget(r: Q, lo: Q, hi: Q, left: Q, right: Q | None, c: Q, tau: Q) -> Q:
    """Exact outward-rounded upper bound on the finite-horizon triangular budget."""
    last = floor((right or 128) / lo)
    if last < 1:
        return Q(0)
    slope = (1 + 1 / r) * c / tau

    def beta_base(t: Q) -> Q:
        return 2 * t / r - 2 + (1 + 1 / r) * max(Q(0), c - slope * t / (1 + 1 / r))

    diag = Z = Zright = cap = sb = sd = Q(0)
    j = 1
    while j <= last:
        t = (j - 1) * lo
        stop = j if t < tau else min(last, max(j, 65 * j // 64))
        end_t = (stop - 1) * hi
        hmin = max(2 + left, 2 + 2 * left - end_t)
        w = c * max(Q(0), 1 - t / tau)
        theta = (min(c / (2 + 2 * left), w / hmin) if tau <= 2 + 2 * left else c / 2) if w else Q(0)
        beta = (
            min(beta_base(t), beta_base(end_t), beta_base(min(max(t, tau), end_t)))
            + (2 - theta) * lo / (2 * r)
        )
        p_slope = 2 - hi - 2 * r / (2 - theta)
        p = 2 - 2 * hi + p_slope * (j * lo if p_slope >= 0 else min(stop * hi, right or stop * hi))
        require(beta > 0 and p > 0, f"Nonpositive local weights at lo={lo}, left={left}, j={j}")
        width = stop - j + 1
        sb = upper(sb + width * Z / (j * beta))
        if w:
            add = w * w * j * hi**2 / beta
            Z = upper(Z + add / hmin**2)
            cap = upper(cap + add)
            diag = max(diag, w * hi / (hmin * beta))
            if right is not None:
                Zright = upper(Zright + add / (2 + 2 * right - (j - 1) * lo) ** 2)
        ratio = min(cap, Zright * (2 + 2 * right - j * lo) ** 2) if right is not None else cap
        sd = upper(sd + width * ratio / (j * p))
        j = stop + 1

    if right is None:
        require(
            (last - 1) * lo >= tau and last * lo >= 2 * r + 2 * lo and 2 - hi - r > 0,
            "Asymptotic tail condition violated in triangular_budget",
        )
        sd += cap / ((2 - hi - r) * lo * last)
        sb += Z * r / (lo * last)

    T0 = max(left, lo)
    kap = kappa_expr(T0, r)
    require(kap > 0, f"Nonpositive kappa({T0}, {r})")
    return upper(diag + upper_sqrt(sb / 2) + Z / (4 * kap) + sd / 4)


def verify_shifted_triangular_band(r: Q, lo: Q, upper_lambda: Q, c: Q, tau: Q) -> dict:
    """Verify triangular sum budget < 1 across all N >= 2 and lambda in [lo, upper_lambda]."""
    require((1 + r) ** 2 > 8, "Triangular band rho does not exceed r_*")
    _verify_kappa_t_increasing(r)

    start_lo = lo
    budget_limit = Q(24, 25) if tau > 2 else Q(1)
    time_grid = [Q(0), lo]
    while time_grid[-1] < 64:
        time_grid.append(min(Q(64), time_grid[-1] * Q(9, 8)))
    worst = Q(0)
    cells = 0
    cur = lo
    while cur < upper_lambda:
        hi = min(upper_lambda, cur * Q(65, 64))
        for left, right in zip(time_grid, time_grid[1:] + [None]):
            val = triangular_budget(r, cur, hi, left, right, c, tau)
            require(val < budget_limit,
                    f"Triangular budget exceeds {budget_limit} on [{cur},{hi}]x[{left},{right}]: {val}")
            worst = max(worst, val)
            cells += 1
        cur = hi
    return {
        "interval": f"[{start_lo}, {upper_lambda}]",
        "rho": str(r),
        "cells": cells,
        "worst_upper_bound": str(worst),
    }


def _star_scaled_residual(n: int, lam: Q, rho: Q) -> list[list[Q]]:
    """Reduced quadratic form of lambda * (R^2 - W_n) in basis (a_0..a_{n-1}, d_0-d_{n-1}..d_{n-2}-d_{n-1})."""
    k = n - 1
    dim = 2 * n
    matrix = [[Q(0) for _ in range(dim)] for _ in range(dim)]
    for i in range(n):
        matrix[i][i] = (Q(1) if i < k else Q(k - 1)) / rho
        matrix[n + i][n + i] = 2 - lam if i < k else -k * (2 + k * lam)

    def sym_add(left: dict[int, Q], right: dict[int, Q], weight: Q) -> None:
        for h, a in left.items():
            for j, b in right.items():
                term = weight * a * b / 2
                matrix[h][j] += term
                matrix[j][h] += term

    for i in range(k):
        p = {n + j: lam for j in range(i, k)}
        p.update({i: Q(-1), k: Q(1)})
        ydiff = dict(p)
        ydiff[n + i] -= 1
        ydiff[n + k] = Q(1)
        back_f = Q(2 * i, k - i)
        back_g = back_f + 2 / ((k - i) * lam)
        forward_f, forward_g = 2 + back_f, 2 + back_g
        sym_add({k: forward_f, i: -back_f}, p, Q(1))
        sym_add({n + k: forward_g, k: -forward_g, n + i: -back_g, i: back_g}, ydiff, Q(1))
        sym_add({i: Q(1), k: Q(-1)}, {i: Q(1), k: Q(-1)}, (forward_f + back_f) / (2 * rho))

    require(all(sum(row[n:]) == 0 for row in matrix), f"Star startup n={n}: expected translation null vector")
    return [[lam * x for x in row[:-1]] for row in matrix[:-1]]


def _check_star_expansion(n: int, lam: Q, matrix: list[list[Q]], rho: Q) -> None:
    k = n - 1
    a = [Q((-1) ** i * (i + 2), 3) for i in range(n)]
    d = [Q(1 - i * i, 5) for i in range(n)]
    f = [Q(i + 7, 4) for i in range(n)]
    g = [Q(3 * i - 2, 7) for i in range(n)]
    w = Q(7, 3)
    x, y = [], []
    for ai, di in zip(a, d, strict=True):
        x.append(w - ai)
        y.append(w - ai - di)
        w -= lam * di
    b = [di - ai for ai, di in zip(a, d, strict=True)]
    t = k * lam
    potential = (x[k] + a[k]) ** 2 + 2 * t * (f[k] + g[k]) + t * (t + 2) * d[k] ** 2 - (k - 1) * lam * a[k] ** 2 / rho
    remainder = Q(7, 3) ** 2 - potential
    for i in range(k):
        anchor = a[i] * x[i] - f[i] - a[i] ** 2 / (2 * rho) + b[i] * y[i] - g[i]
        remainder -= 2 * lam * anchor
        back = Q(2 * i, k - i)
        for values, positions, slopes, penalty, weight in (
            (f, x, a, (a[i] - a[k]) ** 2 / (2 * rho), back),
            (g, y, b, Q(0), back + 2 / ((k - i) * lam)),
        ):
            for h, j, mult in ((i, k, weight + 2), (k, i, weight)):
                row = values[h] - values[j] - slopes[j] * (positions[h] - positions[j]) - penalty
                remainder -= lam * mult * row
    z = a + [di - d[k] for di in d[:k]]
    quad = sum(z[i] * sum(v * s for v, s in zip(row, z, strict=True)) for i, row in enumerate(matrix))
    require(remainder == quad, f"Star startup n={n}: reduced matrix mismatch against explicit potential")


def verify_star_startup_interval() -> dict:
    """Verify [1/14, 1/3] at rho = 64/35 via finite-prefix budgets + exact LDL^T star-startup + shifted tail."""
    rho = Q(64, 35)
    low, high = Q(1, 14), Q(1, 3)
    require((1 + rho) ** 2 > 8, "Star startup rho does not exceed r_*")

    # 1. Shifted tail exact polynomial determinant W_i >= W_{i+1} for (i-1)*lambda >= 3 on (0, 1/3].
    # det(lam) = 2*p*b/rho - b - p*(1-v)^2/rho^2 for v = 0 and v = lam/3
    l_p = [Q(0), Q(1)]
    for v_poly, expected in [
        ([], [Q(35 * 82, 4096), Q(-35 * 105, 4096)]),
        ([Q(0), Q(1, 3)], [Q(776, 36864), Q(9275, 36864), Q(-19810, 36864), Q(6125, 36864)]),
    ]:
        # Multiply by lam: p*lam = (2 - lam)*lam + 2*(1 - lam)*v
        p_lam = p_add(p_mul([Q(2), Q(-1)], l_p), p_mul([Q(2), Q(-2)], v_poly))
        # b*lam = (2/rho)*lam - 2*v - (lam/rho)*v^2
        b_lam = p_sub(p_sub(p_scale(Q(2) / rho, l_p), p_scale(Q(2), v_poly)), p_scale(Q(1) / rho, p_mul(l_p, p_mul(v_poly, v_poly))))
        # lam^2 * det = (2/rho)*(p*lam)*(b*lam) - lam*(b*lam) - (p*lam)*(1-v)^2*lam / rho^2
        det_lam2 = p_sub(
            p_sub(
                p_scale(Q(2) / rho, p_mul(p_lam, b_lam)),
                p_mul(l_p, b_lam),
            ),
            p_scale(Q(1) / (rho * rho), p_mul(l_p, p_mul(p_lam, p_mul(p_sub([Q(1)], v_poly), p_sub([Q(1)], v_poly))))),
        )
        require(det_lam2 == p_mul(p_mul(l_p, l_p), expected), "Star startup tail determinant formula mismatch")
    require(9275 - 19810 * high > 0 and 82 - 105 * high > 0, "Star startup tail positivity failed")
    require(2 / rho - Q(2, 3) - (high / 3) ** 2 / rho > 0, "Star startup tail diagonal failed")

    # 2. Finite-output prefix cells 2 <= N < m(lambda) (i.e. (N-1)*lambda < 3).
    c = Q(13, 4) * rho / (1 + rho)
    tau = Q(21, 20) * rho
    prefix_cells = 0
    largest = Q(0)
    for k in range(1, 1 + int(3 / low)):
        pending = [(low, min(high, Q(3, k)))]
        while pending:
            lo_c, hi_c = pending.pop()
            if hi_c / lo_c <= Q(65, 64):
                bound = triangular_budget(rho, lo_c, hi_c, k * lo_c, k * hi_c, c, tau)
                if bound < 1:
                    largest = max(largest, bound)
                    prefix_cells += 1
                    continue
            require(hi_c - lo_c > Q(1, 10**6), f"Prefix cell refinement stalled at k={k}, [{lo_c},{hi_c}]")
            mid = (lo_c + hi_c) / 2
            pending.extend([(lo_c, mid), (mid, hi_c)])

    # 3. 33 quadratic Bernstein star-startup intervals n = 10..42 plus endpoint n = 9 at lambda = 1/3,
    #    certified uniformly by exact rational pivoted P M P^T = L D L^T.
    startup_intervals = 0
    star_ldlt_matrices = 0
    for n in range(9, 43):
        lo_n, hi_n = Q(3, n), min(high, Q(3, n - 1))
        left = _star_scaled_residual(n, lo_n, rho)
        _check_star_expansion(n, lo_n, left, rho)
        info1 = pivoted_ldlt_psd(left, f"star[{lo_n},{hi_n}]@{n}:left")
        require(info1["rank"] == len(left), f"Star startup left n={n} not full rank")
        star_ldlt_matrices += 1
        if lo_n == hi_n:
            continue
        right = _star_scaled_residual(n, hi_n, rho)
        middle = _star_scaled_residual(n, (lo_n + hi_n) / 2, rho)
        control = [
            [2 * m_ij - (a_ij + b_ij) / 2 for a_ij, b_ij, m_ij in zip(lr, rr, mr, strict=True)]
            for lr, rr, mr in zip(left, right, middle, strict=True)
        ]
        info2 = pivoted_ldlt_psd(control, f"star[{lo_n},{hi_n}]@{n}:ctrl")
        info3 = pivoted_ldlt_psd(right, f"star[{lo_n},{hi_n}]@{n}:right")
        require(info2["rank"] == len(control) and info3["rank"] == len(right), f"Star startup n={n} degenerate")
        star_ldlt_matrices += 2
        startup_intervals += 1

    return {
        "interval": "[1/14, 1/3]",
        "rho": str(rho),
        "prefix_cells": prefix_cells,
        "prefix_worst_upper_bound": str(largest),
        "bernstein_startup_intervals": startup_intervals,
        "bernstein_ldlt_matrices_verified": star_ldlt_matrices,
    }


def verify_all_small_relaxation() -> list[dict]:
    """Run all four small-relaxation verifiers covering 0 < lambda <= 1/3."""
    r_shift = Q(64, 35)
    c_shift = Q(13, 4) * r_shift / (1 + r_shift)
    return [
        verify_endpoint_envelope(Q(11, 6), Q(1, 64)),
        verify_shifted_triangular_band(r_shift, Q(1, 64), Q(1, 20), c_shift, Q(5, 4) * r_shift),
        verify_shifted_triangular_band(r_shift, Q(1, 20), Q(1, 14), c_shift, Q(21, 20) * r_shift),
        verify_star_startup_interval(),
    ]
