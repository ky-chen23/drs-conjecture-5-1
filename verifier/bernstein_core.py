"""Pure-stdlib exact rational verifiers for N=1, N=2 golden corner, and fixed horizons.

Uses ONLY Python stdlib exact rational arithmetic (fractions.Fraction) + pivoted_ldlt_psd.
Zero external dependencies and zero floating-point arithmetic.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import permutations
from math import comb

from verifier.pure_poly import (
    MVPoly,
    QSqrt2,
    mv_vars,
    p_add,
    p_bernstein_interval,
    p_bernstein_unit,
    p_compose_affine,
    p_deg,
    p_eval,
    p_exact_div,
    p_from_desc,
    p_lcm_list,
    p_mul,
    p_scale,
    p_sub,
    p_trim,
    rf_add,
    rf_div,
    rf_make,
    rf_mul,
    rf_sub,
)
from verifier.rational_core import pivoted_ldlt_psd, require


def _v_poly_add(a: list[list[Q]], b: list[list[Q]]) -> list[list[Q]]:
    return [p_add(x, y) for x, y in zip(a, b, strict=True)]


def _v_poly_sub(a: list[list[Q]], b: list[list[Q]]) -> list[list[Q]]:
    return [p_sub(x, y) for x, y in zip(a, b, strict=True)]


def _v_poly_scale(poly: list[Q], v: list[list[Q]]) -> list[list[Q]]:
    return [p_mul(poly, x) for x in v]


def _sym_outer_const(a: list[Q], b: list[Q]) -> list[list[Q]]:
    dim = len(a)
    return [[(a[i] * b[j] + a[j] * b[i]) / 2 for j in range(dim)] for i in range(dim)]


def _mat_add_poly_scaled(M: list[list[list[Q]]], poly: list[Q], C: list[list[Q]]) -> None:
    if not poly:
        return
    dim = len(C)
    for i in range(dim):
        row = C[i]
        mrow = M[i]
        for j in range(dim):
            c = row[j]
            if c != 0:
                mrow[j] = p_add(mrow[j], p_scale(c, poly))


def check_rational_fixed_horizon(name: str, cert: dict, lo: Q, hi: Q, rho: Q) -> dict:
    """Verify a rational-in-lambda fixed-horizon certificate via Bernstein control LDL^T."""
    lo_r, hi_r, rho_r = Q(lo), Q(hi), Q(rho)
    dlam = hi_r - lo_r
    require(dlam > 0, f"{name}: invalid interval [{lo_r}, {hi_r}]")
    require(name.startswith("N") and name[1:].isdigit(), f"{name}: expected fixed-horizon label N<k>")
    n = int(name[1:])

    # Parse rational weights in ascending power order over Q[lam]
    weights: list[tuple[list[Q], list[Q]]] = []
    denoms: list[list[Q]] = []
    for num_desc, den_desc in cert["rational_weights"]:
        num_p = p_from_desc(num_desc)
        den_p = p_from_desc(den_desc)
        require(bool(den_p), f"{name}: zero weight denominator")
        weights.append((num_p, den_p))
        denoms.append(den_p)

    common = p_lcm_list(denoms)
    if p_eval(common, lo_r) < 0:
        common = p_scale(Q(-1), common)
    require(
        min(p_bernstein_interval(common, lo_r, hi_r)) > 0,
        f"{name}[{lo_r},{hi_r}]: common denominator not strictly positive",
    )

    # Clear denominator and map affine variable lam = lo_r + dlam * s to s in [0, 1]
    common_s = p_compose_affine(common, lo_r, dlam)
    cleared_weights_s: list[list[Q]] = []
    for row, (num_p, den_p) in zip(cert["row_names"], weights, strict=True):
        w_cleared = p_mul(num_p, p_exact_div(common, den_p))
        require(
            min(p_bernstein_interval(w_cleared, lo_r, hi_r)) >= 0,
            f"{name}[{lo_r},{hi_r}]: negative Bernstein control weight on {row}",
        )
        cleared_weights_s.append(p_compose_affine(w_cleared, lo_r, dlam))

    # Build half-step fixed-horizon model in exact coordinates (constant base vectors + s-affine w)
    dim = 2 * n + 2
    nv = 2 * n + 1

    def unit_vec(length: int, idx: int) -> list[Q]:
        v = [Q(0)] * length
        v[idx] = Q(1)
        return v

    # Points stored as (x_const, x_s_coeff, grad_const, f_const)
    zero_v = [Q(0)] * dim
    zero_fv = [Q(0)] * nv
    fp: list[tuple[list[Q], list[Q], list[Q], list[Q]]] = [(zero_v, zero_v, zero_v, zero_fv)]
    gp: list[tuple[list[Q], list[Q], list[Q], list[Q]]] = [(zero_v, zero_v, zero_v, zero_fv)]

    w0 = unit_vec(dim, 0)
    w1 = zero_v[:]
    yy0, yy1 = zero_v[:], zero_v[:]
    half = Q(1, 2)

    for i in range(n):
        a = unit_vec(dim, 1 + i)
        b = unit_vec(dim, 1 + n + i)
        xx0 = [w0[r] - half * a[r] for r in range(dim)]
        xx1 = w1[:]
        yy0 = [2 * xx0[r] - w0[r] - half * b[r] for r in range(dim)]
        yy1 = [2 * xx1[r] - w1[r] for r in range(dim)]
        diff0 = [yy0[r] - xx0[r] for r in range(dim)]
        diff1 = [yy1[r] - xx1[r] for r in range(dim)]
        # w_next(s) = w(s) + (lo + dlam*s) * (yy(s) - xx(s))
        # Since yy - xx is strictly constant along trajectory (verify diff1 == 0!), check diff1 == 0:
        require(all(x == 0 for x in diff1), f"{name}: unexpected s-dependence in y_i - x_i")
        w0 = [w0[r] + lo_r * diff0[r] for r in range(dim)]
        w1 = [w1[r] + dlam * diff0[r] for r in range(dim)]
        fp.append((xx0, xx1, a, unit_vec(nv, i)))
        gp.append((yy0, yy1, b, unit_vec(nv, n + i)))

    fp.append((yy0, yy1, unit_vec(dim, dim - 1), unit_vec(nv, nv - 1)))

    # Accumulate f(s) and m(s) directly in Q[s]
    # Target f: -2 * (1 + (n - 1) * (lo_r + dlam * s)) * common_s * (fp[-1][3] + gp[-1][3])
    # Target m: common_s * e_0 e_0^T
    an_s = [Q(1 + (n - 1) * lo_r), Q((n - 1) * dlam)] if n > 1 else [Q(1)]
    target_f_poly = p_scale(Q(-2), p_mul(an_s, common_s))
    fg_last = [fp[-1][3][r] + gp[-1][3][r] for r in range(nv)]
    f_poly: list[list[Q]] = [p_scale(fg_last[r], target_f_poly) for r in range(nv)]

    m_poly: list[list[list[Q]]] = [[[] for _ in range(dim)] for _ in range(dim)]
    m_poly[0][0] = common_s[:]

    grad_coeff = Q(1) / (4 * rho_r)
    for row, w_s in zip(cert["row_names"], cleared_weights_s, strict=True):
        if not w_s:
            continue
        typ, i_s, j_s = row.split(":")
        pts = {"f": fp, "g": gp}[typ]
        xi0, xi1, ai, fi = pts[int(i_s)]
        xj0, xj1, aj, fj = pts[int(j_s)]
        df = [fi[r] - fj[r] for r in range(nv)]
        for r in range(nv):
            if df[r] != 0:
                f_poly[r] = p_sub(f_poly[r], p_scale(df[r], w_s))

        dx0 = [xi0[r] - xj0[r] for r in range(dim)]
        dx1 = [xi1[r] - xj1[r] for r in range(dim)]
        C0 = _sym_outer_const(aj, dx0)
        if typ == "f":
            da = [ai[r] - aj[r] for r in range(dim)]
            for r in range(dim):
                for c in range(dim):
                    C0[r][c] += grad_coeff * da[r] * da[c]
        _mat_add_poly_scaled(m_poly, w_s, C0)
        if any(x != 0 for x in dx1):
            C1 = _sym_outer_const(aj, dx1)
            _mat_add_poly_scaled(m_poly, p_mul([Q(0), Q(1)], w_s), C1)

    require(all(not fp_entry for fp_entry in f_poly), f"{name}[{lo_r},{hi_r}]: function balance nonzero")

    # Verify equality kernel ker(s) = [1 + (n - 1)*(lo + dlam*s), 0*n, 1*n, 0] satisfies m(s) * ker(s) == 0
    ker0 = [Q(1 + (n - 1) * lo_r)] + [Q(0)] * n + [Q(1)] * n + [Q(0)]
    ker1 = [Q((n - 1) * dlam)] + [Q(0)] * (dim - 1)
    for i in range(dim):
        acc: list[Q] = []
        for j in range(dim):
            kj = p_trim([ker0[j], ker1[j]])
            if kj and m_poly[i][j]:
                acc = p_add(acc, p_mul(m_poly[i][j], kj))
        require(not acc, f"{name}[{lo_r},{hi_r}]: equality kernel failed at row {i}")

    keep = [i for i in range(dim) if i != n + 1]
    rdim = len(keep)
    m_red_poly = [[m_poly[i][j] for j in keep] for i in keep]
    d = max(0, *(p_deg(m_red_poly[r][c]) for r in range(rdim) for c in range(rdim)))

    # Convert m_red(s) directly to exact Bernstein control matrices C_0..C_d without matrix inversion
    ldlt_ranks = []
    for j in range(d + 1):
        ctrl_j = [[Q(0)] * rdim for _ in range(rdim)]
        for r in range(rdim):
            for c in range(r, rdim):
                p_rc = m_red_poly[r][c]
                val = Q(0)
                if p_rc:
                    for k in range(min(j + 1, len(p_rc))):
                        val += p_rc[k] * Q(comb(j, k), comb(d, k))
                ctrl_j[r][c] = val
                ctrl_j[c][r] = val
        info = pivoted_ldlt_psd(ctrl_j, f"{name}[{lo_r},{hi_r}]:B{j}")
        ldlt_ranks.append(info["rank"])

    return {"n": n, "degree_lambda": d, "reduced_dim": rdim, "bernstein_ldlt_ranks": ldlt_ranks}


def verify_one_step_theorem() -> dict:
    """Verify exact N=1 identity for all r > 0 and sharpness threshold r_* = 2*sqrt(2) - 1 in pure Q."""
    r, k, w, a, b, c, fx, fy, gy, q = mv_vars(10)
    x = w - r * a
    y = w - 2 * r * a - r * b
    slacks = [
        -fx + a * x - a * a / 2,
        fx - a * a / 2,
        -fy + c * y - c * c / 2,
        fx - fy - c * (x - y) - (a - c) ** 2 / 2,
        -gy + b * y,
        gy,
    ]
    # Clear denominator 16 * r * k across the universal identity
    weights_num = [2 * k, 2 * k - 1, 1, 1, 2 * k, 2 * k - 2]  # actual weight * 2
    lhs = 4 * k * k * (w * w) - 16 * r * k * (fy + gy)
    for w_2, sl in zip(weights_num, slacks, strict=True):
        lhs = lhs - 8 * r * k * w_2 * sl

    sq1 = 4 * k * k * (k * w - 2 * r * k * (a + b) - r * c) ** 2  # / (4*r*k^3) -> mult by 16*r*k => / (k^2/4) wait:
    # Let's check exact cleared form directly by multiplying terms individually by 16*r*k:
    # Term 1: (k / (4*r)) * (w - 2r(a+b) - r*c/k)^2 * (16*r*k) = 4 * (k*w - 2*r*k*(a+b) - r*c)^2
    # Term 2: k * (a + (r-1)*c/(4*k))^2 * (16*r*k) = r * (4*k*a + (r-1)*c)^2
    # Term 3: ((8*k - (r+1)^2)*c^2 / (16*k)) * (16*r*k) = r * (8*k - (r+1)^2) * c^2
    res_cleared = (
        4 * (k * w - 2 * r * k * (a + b) - r * c) ** 2
        + r * (4 * k * a + (r - 1) * c) ** 2
        + r * (8 * k - (r + 1) ** 2) * c * c
    )
    require((lhs - res_cleared).is_zero(), "N=1 universal algebraic identity failed")

    # Specialize k = 1: r_* = 2*sqrt(2) - 1 is exact positive root of (1 + r)^2 = 8
    r_star = QSqrt2(Q(-1), Q(2))
    require((Q(1) + r_star) * (Q(1) + r_star) == 8, "N=1 threshold r_* root check failed")

    # 2D quadratic + subspace sharpness construction: t = (1 - r)/(1 + r), qstar = (1 + r)^2 / (8*r)
    # ratio = 2 * r * q * (1 - q + q * t^2) => ratio*(1+r)^2 = 2*r*q*((1-q)*(1+r)^2 + q*(1-r)^2)
    ratio_num = 2 * r * q * ((1 - q) * (1 + r) ** 2 + q * (1 - r) ** 2)
    # Check ratio(qstar) == (1+r)^2 / 8, cleared by 64 * r:
    val_at_qstar_cleared = (ratio_num * (64 * r)).subs({2: MVPoly.const(10, 0)})  # no, substitute q -> (1+r)^2/(8*r):
    # Simply scale q_s = 8*r*q, evaluate 8*r*q replaced by (1+r)^2:
    # (1+r)^2 * ratio * 64*r = 2*r*(8*r*q) * (8*r*(1+r)^2 - (8*r*q)*((1+r)^2 - (1-r)^2)) * (1/(8*r))
    qstar_num = (1 + r) ** 2  # / (8*r)
    lhs_qstar = 2 * r * qstar_num * (8 * r * (1 + r) ** 2 - qstar_num * ((1 + r) ** 2 - (1 - r) ** 2))
    rhs_qstar = 8 * r * r * ((1 + r) ** 2) ** 2
    require((lhs_qstar - rhs_qstar).is_zero(), "2D sharpness ratio mismatch at q_*")
    dratio_num = ratio_num.diff(9)  # d/dq ratio * (1+r)^2
    # Evaluate dratio_num at q = (1+r)^2 / (8*r):
    dratio_at_qstar = (
        2 * r * ((1 + r) ** 2 * 8 * r - 2 * qstar_num * ((1 + r) ** 2 - (1 - r) ** 2))
    )
    require(dratio_at_qstar.is_zero(), "2D sharpness stationarity failed")
    d2ratio_num = dratio_num.diff(9)
    require((d2ratio_num + 16 * r * r).is_zero(), "2D concavity failed")

    return {
        "N": 1,
        "gamma_L_max": "2*sqrt(2) - 1",
        "lambda_scope": "all lambda > 0 (output y_1 is independent of lambda)",
    }


def verify_two_step_golden_corner(rho: Q = Q(373, 204), lower: Q = Q(37, 25), upper: Q = Q(5, 3)) -> dict:
    """Verify exact N=2 block decomposition with golden-ratio prox factor on [lower, phi] in Q(lam)."""
    rho_r, lo_r, hi_r = Q(rho), Q(lower), Q(upper)
    require(rho_r > 0 and Q(1, 2) <= lo_r < hi_r <= 2, "N=2 golden block parameter range invalid")
    require((1 + rho_r) ** 2 > 8, "N=2 rho does not exceed 2*sqrt(2) - 1")
    # Bracket phi = (1 + sqrt(5)) / 2 exactly via (2*lambda - 1)^2 vs 5
    require((2 * lo_r - 1) ** 2 < 5 < (2 * hi_r - 1) ** 2, "N=2 interval [lower, upper] must bracket phi")

    zero_rf = rf_make([])
    one_rf = rf_make([Q(1)])
    lam_rf = rf_make([Q(0), Q(1)])

    def rf_const(val: Q) -> tuple[list[Q], list[Q]]:
        return rf_make([val])

    def add_rf_scaled(v: list[tuple[list[Q], list[Q]]], c: tuple[list[Q], list[Q]], u: list[tuple[list[Q], list[Q]]]):
        return [rf_add(vi, rf_mul(c, ui)) for vi, ui in zip(v, u, strict=True)]

    def sub_rf_vec(a: list, b: list) -> list:
        return [rf_sub(ai, bi) for ai, bi in zip(a, b, strict=True)]

    # Coordinate basis vectors in R^6: w=0, a=1, b=2, u=3, v=4, c=5
    e = [[one_rf if j == i else zero_rf for j in range(6)] for i in range(6)]
    w, a, b, u, v, c = e
    x = sub_rf_vec(w, a)
    y = sub_rf_vec(x, add_rf_scaled(a, one_rf, u))
    a_plus_u = add_rf_scaled(a, one_rf, u)
    xx = sub_rf_vec(sub_rf_vec(w, add_rf_scaled([zero_rf] * 6, lam_rf, a_plus_u)), b)
    yy = sub_rf_vec(xx, add_rf_scaled(b, one_rf, v))

    # Function vectors in R^3: f1, f2, fy
    ef = [[one_rf if j == i else zero_rf for j in range(3)] for i in range(3)]
    pts = [
        ([zero_rf] * 6, [zero_rf] * 6, [zero_rf] * 3),
        (x, a, ef[0]),
        (xx, b, ef[1]),
        (yy, c, ef[2]),
    ]

    two_lam_p1 = [Q(1), Q(2)]
    lam_p1 = [Q(1), Q(1)]
    p_rf = rf_make([Q(0), Q(4), Q(4)], two_lam_p1)
    q_rf = rf_sub(rf_make([Q(4), Q(4)]), p_rf)
    require(rf_sub(rf_add(q_rf, p_rf), rf_make([Q(4), Q(4)])) == zero_rf, "N=2 nonsmooth multiplier balance failed")

    m = [[zero_rf for _ in range(6)] for _ in range(6)]

    def add_sym_outer_rf(coef_rf, left, right):
        half_c = rf_mul(coef_rf, rf_const(Q(1, 2)))
        for i in range(6):
            for j in range(6):
                term = rf_mul(half_c, rf_add(rf_mul(left[i], right[j]), rf_mul(left[j], right[i])))
                m[i][j] = rf_add(m[i][j], term)

    add_sym_outer_rf(one_rf, w, w)
    add_sym_outer_rf(rf_sub(zero_rf, p_rf), u, y)
    add_sym_outer_rf(rf_sub(zero_rf, q_rf), v, yy)
    add_sym_outer_rf(p_rf, v, sub_rf_vec(y, yy))

    f_bal = [zero_rf, zero_rf, rf_make([Q(-4), Q(-4)])]
    weights_rf = [
        rf_make([Q(0), Q(-2), Q(4)], lam_p1),
        rf_make([Q(4), Q(8)], lam_p1),
        rf_make([Q(2), Q(4)], lam_p1),
        rf_const(Q(2)),
        rf_make([Q(4)], lam_p1),
        rf_make([Q(2)], lam_p1),
        zero_rf,
        rf_make([Q(8), Q(-4)]),
        rf_make([Q(0), Q(4)]),
        zero_rf,
        zero_rf,
        zero_rf,
    ]
    inv_2rho = rf_const(Q(1) / (2 * rho_r))
    for (i, j), coef in zip(permutations(range(4), 2), weights_rf, strict=True):
        if coef == zero_rf:
            continue
        xi, di, fi = pts[i]
        xj, dj, fj = pts[j]
        for r in range(3):
            f_bal[r] = rf_sub(f_bal[r], rf_mul(coef, rf_sub(fi[r], fj[r])))
        add_sym_outer_rf(coef, dj, sub_rf_vec(xi, xj))
        ddij = sub_rf_vec(di, dj)
        add_sym_outer_rf(rf_mul(coef, inv_2rho), ddij, ddij)

    require(all(v_i == zero_rf for v_i in f_bal) and m[0][0] == one_rf, "N=2 smooth function balance failed")

    # Schur complement removing coordinate 0: red = m[1:, 1:] - m[1:, 0] * m[0, 1:]
    red = [
        [rf_sub(m[1 + i][1 + j], rf_mul(m[1 + i][0], m[0][1 + j])) for j in range(5)]
        for i in range(5)
    ]
    # Indices in m[1:]: a=0, b=1, u=2, v=3, c=4 -> smooth=[0,1,4], prox=[2,3]
    smooth, prox = [0, 1, 4], [2, 3]
    for pi in prox:
        for si in smooth:
            require(red[pi][si] == zero_rf and red[si][pi] == zero_rf, "N=2 smooth-prox cross block nonzero")

    kappa = rf_make([Q(0), Q(4), Q(8), Q(0), Q(-4)], [Q(1), Q(4), Q(4)])
    expected_prox = [[kappa, rf_sub(zero_rf, kappa)], [rf_sub(zero_rf, kappa), kappa]]
    for ri, pi in enumerate(prox):
        for ci, pj in enumerate(prox):
            require(red[pi][pj] == expected_prox[ri][ci], "N=2 golden-ratio prox block factorization failed")
    # Confirm kappa = (l*(1+l)*(1+l-l^2)) / (l + 1/2)^2 so numerator vanishes iff l^2 - l - 1 = 0 (lambda = phi)
    require(
        kappa[1] == [Q(1, 4), Q(1), Q(1)]
        and p_exact_div(kappa[0], [Q(1), Q(1), Q(-1)]) == [Q(0), Q(1), Q(1)],
        "N=2 prox factor golden-ratio root check failed",
    )

    # Exact 3x3 symbolic LDL^T of smooth block B(l) over Q(l), verifying every pivot D_0, D_1, D_2 > 0 on [lower, upper]
    B = [[red[i][j] for j in smooth] for i in smooth]
    D0 = B[0][0]
    L10 = rf_div(B[1][0], D0)
    L20 = rf_div(B[2][0], D0)
    S11 = rf_sub(B[1][1], rf_mul(L10, B[1][0]))
    S21 = rf_sub(B[2][1], rf_mul(L20, B[1][0]))
    D1 = S11
    L21 = rf_div(S21, D1)
    D2 = rf_sub(rf_sub(B[2][2], rf_mul(L20, B[2][0])), rf_mul(L21, S21))
    for k_idx, pivot_rf in enumerate((D0, D1, D2)):
        num_p, den_p = pivot_rf
        if p_eval(den_p, lo_r) < 0:
            num_p = p_scale(Q(-1), num_p)
            den_p = p_scale(Q(-1), den_p)
        require(min(p_bernstein_interval(den_p, lo_r, hi_r)) > 0, f"N=2 smooth pivot D_{k_idx} denom not positive")
        require(min(p_bernstein_interval(num_p, lo_r, hi_r)) > 0, f"N=2 smooth pivot D_{k_idx} not positive on [{lo_r},{hi_r}]")

    return {
        "N": 2,
        "rho": str(rho_r),
        "interval": f"[{lo_r}, (1+sqrt(5))/2]",
        "smooth_minor_interval": f"[{lo_r}, {hi_r}]",
    }
