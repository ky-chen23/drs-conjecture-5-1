"""Exact rational verifiers for under-relaxed intervals [1/3, 1] up to r_* = 2*sqrt(2)-1.

Uses ONLY Python standard library exact arithmetic (fractions.Fraction) and pivoted_ldlt_psd.
Zero external dependencies.
"""
from __future__ import annotations

from fractions import Fraction as Q

from verifier.bernstein_core import check_rational_fixed_horizon
from verifier.pure_poly import (
    MVPoly,
    mv_vars,
    p_compose_affine,
    p_eval,
    p_trim,
    rf_add,
    rf_div,
    rf_make,
    rf_mul,
    rf_sub,
)
from verifier.rational_core import (
    FVAL_SHARED,
    load_cert,
    replay_corrected_start,
    replay_potential_link,
    require,
)


def verify_three_point_terminal_and_local_energy() -> None:
    """Verify exact local energy identities and three-point terminal decomposition in Q."""
    # Variables: 0:i, 1:l, 2:r, 3:a, 4:b, 5:d, 6:D, 7:J, 8:S, 9:theta
    i, l, r, a, b, d, D, J, S, theta = mv_vars(10)
    t_i, u_i = (i - 1) * l, i * l
    raw = 2 * l * J + u_i * (2 * (1 + t_i) * d * D - u_i * D * D - 2 * d * b + 2 * a * D + 2 * S)
    # Clear denominator r to stay pure polynomial in MVPoly!
    # r * residual:
    r_residual = r * raw - 2 * i * ((1 + t_i) * (D - b) * (l * d - b - D) * r + t_i * (l * d * b * r - (r + 1) * b * b))
    # Substituted r*corrected*u_i: evaluate at J -> a^2/(2r), S -> b^2/(2r) => r*raw + l*(i*(a-b)^2 - (i-1)*a^2):
    r_sub = (
        l * a * a
        + u_i * (2 * r * (1 + t_i) * d * D - r * u_i * D * D - 2 * r * d * b + 2 * r * a * D + b * b)
        - 2 * i * ((1 + t_i) * (D - b) * (l * d - b - D) * r + t_i * (l * d * b * r - (r + 1) * b * b))
    )
    r_corrected = r_sub + l * (i * (a - b) ** 2 - (i - 1) * a * a)
    # r * l * target (clear u_i = i * l too -> multiply by r * i * l^2):
    target_num = (
        2 * a * a * l
        + 2 * i * r * l * a * D
        - 2 * i * l * a * b
        + i * ((2 - l) * i * l + 2 * (1 - l)) * r * D * D
        + i * (2 * i * l - 2 * r) * b * b
    )
    require((r_corrected - target_num).is_zero(), "Scaled potential step identity failed")

    # Local energy square completion: multiply by 2 * r * (2 - theta)
    r_2mt = 2 * r * (2 - theta)
    local_cleared = (
        theta * (l * J + u_i * S) * r_2mt
        + (2 - theta) * (l * (2 * r * J - a * a) + u_i * (2 * r * S - b * b)) * (2 - theta)
        + l * ((2 - theta) * a + 2 * r * i * D) ** 2
        + i * (2 * (1 + t_i) * (2 - theta) - (l * (2 - theta) + 2 * r) * u_i) * (2 * r) * D * D
        + i * (4 * t_i * (2 - theta) - 4 * r * (2 - theta) + (2 - theta) * (2 - theta) * l) * b * b
    )
    require((r_residual * 2 * (2 - theta) - local_cleared).is_zero(), "Local energy square completion failed")

    # Shifted potential gradient difference identity
    require(((a * a - (a - b) ** 2 - 2 * a * b + b * b)).is_zero(), "Shifted gradient identity failed")

    # Three-point terminal decomposition: 0:t, 1:r, 2:x, 3:d, 4:a, 5:c, 6:fx, 7:fy, 8:g
    t, rv, x, dv, av, cv, fx, fy, gv = mv_vars(9)
    yv = x - dv
    qv = x - (t + 2) * dv
    # Clear denominators r and (t + 2)^2:
    # k = 4*(1+t)/(2+t), h = k*(1+t)
    # 2*r*(2+t)^2 * (raw_term - weighted_slacks - res_term) == 0
    k_num = 4 * (1 + t)
    den_t = 2 + t
    h_num = k_num * (1 + t)
    s0 = 2 * rv * (av * x - fx) - av * av
    s1 = 2 * rv * fx - av * av
    s2 = 2 * rv * (cv * yv - fy) - cv * cv
    s3 = 2 * rv * (fx - fy - cv * dv) - (av - cv) ** 2
    s4 = (dv - av) * yv - gv
    raw_term = (x + av) ** 2 + 2 * t * (fx + gv) + t * (t + 2) * dv * dv - 4 * (1 + t) * (fy + gv)
    # 2*r*raw_term - (2*(2+t)*s0 + k*s1 + k*s2 + h*s3 + 4*r*(2+t)*s4) - 2*r*res_term
    lhs_term = (
        2 * rv * (den_t ** 2) * raw_term
        - (den_t ** 2) * (2 * den_t * s0 + 4 * rv * den_t * s4)
        - den_t * (k_num * s1 + k_num * s2 + h_num * s3)
    )
    A_num = 3 * t + 4
    B_num = (k_num * rv - h_num)
    C_num_cleared = 4 * (1 + t) * (den_t ** 2) - 8 * rv * (1 + t) ** 2
    res_cleared = (
        2 * rv * (den_t * (qv + av) - 2 * (1 + t) * cv) ** 2
        + 2 * (den_t ** 2) * A_num * av * av
        + 2 * den_t * B_num * av * cv
        + C_num_cleared * cv * cv
    )
    # Simplify C = 2*(1+t)/r - k^2/4 = 2*(1+t)/r - 4*(1+t)^2/(2+t)^2 => 2*r*(2+t)^2*C = 4*(1+t)*(2+t)^2 - 8*r*(1+t)^2
    require((lhs_term - res_cleared).is_zero(), "Three-point terminal identity failed")

    # Scaled terminal determinant (A - t/r)*C - B^2 and kappa(t, r) identity
    t_m, r_m = mv_vars(2)
    det_scaled = 12 * t_m**2 + (36 - 4 * r_m**2 - 8 * r_m) * t_m + 4 * (8 - (1 + r_m) ** 2)
    A_p_r = 3 * t_m + 4  # * r
    k_p_d = 4 * (1 + t_m)  # * (t + 2)
    B_p_num = k_p_d * (r_m - 1 - t_m)  # / (2 * r * (t + 2))
    C_p_num = 8 * (1 + t_m) * (t_m + 2) ** 2 - r_m * k_p_d**2  # / (4 * r * (t + 2)^2)
    # 4 * r^2 * (t+2)^2 * ((A_p - t/r)*C_p - B_p^2) = (2t + 4) * C_p_num - B_p_num^2
    lhs_det = (2 * t_m + 4) * C_p_num - B_p_num**2
    require((lhs_det - 4 * (t_m + 1) * det_scaled).is_zero(), "Scaled terminal determinant formula mismatch")

    # Evaluate det_scaled(z + 1, 11/6) directly as polynomial in z:
    z_m = mv_vars(1)[0]
    r_11_6 = MVPoly.const(1, Q(11, 6))
    det_11_6 = 12 * (z_m + 1) ** 2 + (36 - 4 * r_11_6**2 - 8 * r_11_6) * (z_m + 1) + 4 * (8 - (1 + r_11_6) ** 2)
    require(all(det_11_6.coeff_var(0, p).terms.get((0,), Q(0)) > 0 for p in range(3)),
            "Scaled terminal determinant not positive on t >= 1 at r = 11/6")

    # Schur complement: 1 - linear^T block^{-1} linear == kappa(t, r)
    # block = [[1 + A_p, B_p - k_p/2], [B_p - k_p/2, C_p + k_p^2/4]], linear = [1, -k_p/2]
    # Note 1 - v^T M^{-1} v = ((M00 - 1)*M11 - (M01 + k_p/2)^2? wait):
    # v = [1, -k/2]; M00 = 1 + A, M01 = B - k/2, M11 = C + k^2/4
    # det(M) - (M11 + k*M01 + k^2/4 * M00) = (1+A)*(C+k^2/4) - (B-k/2)^2 - (C+k^2/4 + k*(B-k/2) + k^2/4*(1+A))
    # Wait: let's compute the exact 2x2 Schur expression cleared by 4 * r^2 * (2 + t)^2 directly in MVPoly!
    td = t_m + 2
    kp = 4 * (1 + t_m)
    m00 = r_m + 3 * t_m + 4  # * r
    m01 = kp * (r_m - 1 - t_m - r_m)  # = -kp*(1+t_m) wait: B - k/2 = k*(1 - (1+t)/r - 1)/2 = -k*(1+t)/(2r) !
    # Check: B - k/2 = (k - k*(1+t)/r)/2 - k/2 = -k*(1+t)/(2*r) = -kp*(1+t)/(2*r*td)
    m01_cleared = -kp * (1 + t_m)  # / (2 * r * td)
    m11_cleared = 2 * (1 + t_m)  # C + k^2/4 = 2*(1+t)/r  -> / r !!
    # So block = [[m00/r, m01_cleared/(2*r*td)], [m01_cleared/(2*r*td), m11_cleared/r]]
    # det(block) * (4 * r^2 * td^2) = 4 * td^2 * m00 * m11_cleared - m01_cleared^2
    det_blk = 4 * (td**2) * m00 * m11_cleared - m01_cleared**2
    # adj_quad = v^T adj(block) v = m11 + k * m01 + (k^2/4) * m00
    # Wait: linear = [1, -k/2], adj(block) = [[M11, -M01], [-M01, M00]], so v^T adj(M) v = M11 + k*M01 + (k^2/4)*M00
    # Cleared by 4 * r^2 * td^2:
    v_adj_v = 4 * (td**2) * r_m * m11_cleared + 2 * kp * r_m * m01_cleared + (kp**2) * r_m * m00
    kap_num = t_m**3 + (10 - 2 * r_m) * t_m**2 + 2 * (11 - 3 * r_m - r_m**2) * t_m + 2 * (8 - (1 + r_m) ** 2)
    kap_den = t_m**3 + (10 + r_m) * t_m**2 + (22 + 4 * r_m) * t_m + 14 + 4 * r_m
    require(((det_blk - v_adj_v) * kap_den - det_blk * kap_num).is_zero(),
            "Three-point Schur complement kappa(t, r) mismatch")


def _check_tail_ratfunc(lo: Q, hi: Q, rho: Q, v_vals: tuple[Q, ...], shifted: bool, label: str) -> None:
    """Verify exact univariate rational-in-x polynomial positivity on [lo, hi] via Mobius lam = (lo+hi*x)/(1+x)."""
    lam = rf_make([lo, hi], [Q(1), Q(1)])
    one = rf_make([Q(1)])
    two = rf_make([Q(2)])
    r_rf = rf_make([rho])
    for v in v_vals:
        v_rf = rf_make([v])
        p = rf_add(rf_sub(two, lam), rf_div(rf_mul(rf_mul(two, rf_sub(one, lam)), v_rf), lam))
        if shifted:
            b = rf_sub(rf_sub(rf_div(two, r_rf), rf_div(rf_mul(two, v_rf), lam)), rf_div(rf_mul(v_rf, v_rf), r_rf))
            one_mv_sq = rf_make([(1 - v) ** 2])
            det = rf_sub(
                rf_sub(rf_div(rf_mul(two, rf_mul(p, b)), r_rf), b),
                rf_div(rf_mul(p, one_mv_sq), rf_make([rho * rho])),
            )
        else:
            b = rf_sub(rf_div(two, r_rf), rf_div(rf_mul(two, v_rf), lam))
            det = rf_sub(
                rf_sub(rf_div(rf_mul(two, rf_mul(p, b)), r_rf), b),
                rf_div(p, rf_make([rho * rho])),
            )
        for idx, (num_p, den_p) in enumerate((p, b, det)):
            require(min(num_p) >= 0 and min(den_p) > 0, f"{label}: tail polynomial negative")
            if idx < 2:
                require(num_p[0] > 0 and num_p[-1] > 0, f"{label}: tail diagonal degenerate")


def verify_interval_1_3_to_2_3() -> dict:
    """Verify [1/3, 2/3] at rho = 11/6 across all integers N >= 2."""
    rho = Q(11, 6)
    require((1 + rho) ** 2 > 8, "[1/3, 2/3]: rho does not exceed r_*")
    verify_three_point_terminal_and_local_energy()
    _check_tail_ratfunc(Q(1, 3), Q(2, 3), rho, (Q(0), Q(1, 10)), shifted=False, label="[1/3, 2/3]")

    bundle, sha = load_cert("01_interval_1_3_to_2_3.json")
    groups = [
        ("1/3", "1/2", "direct", range(2, 8)),
        ("1/2", "2/3", "direct", range(2, 6)),
        ("1/2", "2/3", "scaled", [6, 7]),
        ("1/3", "2/3", "scaled", [8, 9, 10]),
    ]
    checked = 0
    for l_s, h_s, kind, ns in groups:
        lo, hi = Q(l_s), Q(h_s)
        for n in ns:
            key = f"{kind},11/6,{l_s},{h_s},{n}"
            if kind == "direct":
                check_rational_fixed_horizon(f"N{n}", bundle[key], lo, hi, rho)
            else:
                require((n - 1) * lo >= 1, f"{key}: terminal precondition (n-1)*lo >= 1 failed")
                replay_corrected_start(lo, hi, n, bundle[key], rho, Q(1) / rho)
            checked += 1
    require(checked == len(bundle), "[1/3, 2/3]: unused keys in certificate bundle")
    return {
        "interval": "[1/3, 2/3]",
        "rho": str(rho),
        "certificate": "01_interval_1_3_to_2_3.json",
        "sha256": sha,
        "links_verified": checked,
    }


def verify_interval_2_3_to_7_9() -> dict:
    """Verify [2/3, 7/9] at rho = 11/6 across all integers N >= 2."""
    rho = Q(11, 6)
    lo, hi = Q(2, 3), Q(7, 9)
    require((1 + rho) ** 2 > 8, "[2/3, 7/9]: rho does not exceed r_*")
    _check_tail_ratfunc(lo, hi, rho, (Q(0), Q(1, 6)), shifted=True, label="[2/3, 7/9]")

    bundle, sha = load_cert("02_interval_2_3_to_7_9.json")
    for n in range(2, 6):
        check_rational_fixed_horizon(f"N{n}", bundle[f"direct,11/6,2/3,7/9,{n}"], lo, hi, rho)
    require(5 * lo >= 1, "[2/3, 7/9]: terminal precondition failed at m=6")
    replay_corrected_start(lo, hi, 6, bundle["shifted,11/6,2/3,7/9,6"], rho, Q(4, 5) / rho)
    require(len(bundle) == 5, "[2/3, 7/9]: unused keys in certificate bundle")
    return {
        "interval": "[2/3, 7/9]",
        "rho": str(rho),
        "certificate": "02_interval_2_3_to_7_9.json",
        "sha256": sha,
        "links_verified": 5,
    }


def verify_linear_orbit_compatibility() -> None:
    """Verify via exact MVPoly why function-value redistribution eliminates O(k) linear-orbit drift."""
    # 0:k, 1:l, 2:c, 3:d, 4:cf, 5:c00, 6:c01, 7:c20, 8:c21, 9:c40, 10:c41, 11:ax, 12:an, 13:ay
    k, l, c, d, cf, c00, c01, c20, c21, c40, c41, ax, an, ay = mv_vars(14)
    w, wn = c + d, c + (1 - l) * d
    backbone = lambda j, ww: ww**2 + j * l * (j * l + 2 - 2 * l) * d**2
    fxk, fxn = c * (1 + l) * d - cf, c * d - cf
    fyk, gyk = c * l * d - cf, (d - c) * l * d
    fxafter = c * (1 - l) * d - cf
    values_k = 2 * k * (ax * fxk + an * fxn + ay * fyk + l * gyk)
    values_next = 2 * (k + 1) * (ax * fxn + an * fxafter)
    features_k = (c00 + k * c01) * 2 * w * c + (c20 + k * c21) * 2 * d * c + (c40 + k * c41) * c**2
    features_next = (
        (c00 + (k + 1) * c01) * 2 * wn * c
        + (c20 + (k + 1) * c21) * 2 * d * c
        + (c40 + (k + 1) * c41) * c**2
    )
    jump = backbone(k + 1, wn) - backbone(k, w) + values_next - values_k + features_next - features_k

    distributed = jump.subs(
        {
            11: l - Q(1, 2),
            12: MVPoly.const(14, Q(1, 2)),
            13: MVPoly.const(14, 0),
            6: MVPoly.const(14, 0),
            8: (Q(1, 2) + c00) * l,
        }
    )
    require((distributed - (-2 * cf * l + c**2 * c41)).is_zero(), "Redistributed linear-orbit drift identity failed")
    original = jump.subs({11: MVPoly.const(14, 0), 12: MVPoly.const(14, 0), 13: l, 6: MVPoly.const(14, 0)})
    require((original.coeff_var(0, 1) - 2 * cf * l).is_zero(), "Original O(k) linear-orbit drift obstruction mismatch")


def verify_interval_7_9_to_1() -> list[dict]:
    """Verify [7/9, 8/9] and [8/9, 1] at rho = 373/204 for all N >= 2."""
    verify_linear_orbit_compatibility()
    rho = Q(373, 204)
    require((1 + rho) ** 2 > 8, "[7/9, 1]: rho does not exceed r_*")

    prefix_data, prefix_sha = load_cert("03_interval_7_9_to_1_prefix.json")
    lo, mid, hi = Q(7, 9), Q(8, 9), Q(1)
    prefix_links = 0
    for n in range(2, 10):
        ends = [lo, mid, hi] if n < 9 else [lo, Q(5, 6), mid, Q(17, 18), hi]
        certs_n = prefix_data[f"N{n}"]
        require(len(certs_n) == len(ends) - 1, f"[7/9, 1] N={n}: subinterval count mismatch")
        for left, right, cert in zip(ends[:-1], ends[1:], certs_n, strict=True):
            check_rational_fixed_horizon(f"N{n}", cert, left, right, rho)
            prefix_links += 1

    tail_data, tail_sha = load_cert("04_interval_7_9_to_1_tail.json")
    require(Q(tail_data["rho"]) == rho, "[7/9, 1] tail: rho mismatch")
    ends = (lo, mid, hi)
    results = []
    for c_lo, c_hi, cell in zip(ends[:-1], ends[1:], tail_data["cells"], strict=True):
        require((Q(cell["lo"]), Q(cell["hi"])) == (c_lo, c_hi), "[7/9, 1] tail: cell bounds mismatch")
        first, tail = 10, cell["tail"]
        coefficients = [
            [[Q(value) for value in pair] for pair in feature] for feature in cell["coefficients"]
        ]
        potential = (coefficients, FVAL_SHARED)
        startup = cell["startup"]
        delta = Q(startup["delta"])
        require(delta >= 0, f"[{c_lo},{c_hi}]: negative startup delta")
        require(set(cell["bridges"]) == {str(k) for k in range(first, tail)}, f"[{c_lo},{c_hi}]: bridge keys mismatch")

        s_info = replay_potential_link(
            rho,
            c_lo,
            c_hi,
            first,
            "startup",
            startup["cert"],
            delta,
            potential=potential,
            last_smooth_outputs=startup["retained"],
            include_g_minimum=startup["include_g_minimum"],
        )
        for k in range(first, tail):
            step = cell["bridges"][str(k)]
            future = Q(step["next_delta"])
            require(Q(step["delta"]) == delta and future >= 0, f"[{c_lo},{c_hi}]: bridge {k} delta mismatch")
            replay_potential_link(
                rho,
                c_lo,
                c_hi,
                k,
                "bridge",
                step["cert"],
                delta,
                future,
                potential=potential,
                omit_next_smooth_output=True,
            )
            delta = future
        require(delta == 0, f"[{c_lo},{c_hi}]: final bridge did not reach delta = 0")

        d_info = replay_potential_link(
            rho, c_lo, c_hi, tail, "descent", cell["descent"], potential=potential, omit_next_smooth_output=True
        )
        t_info = replay_potential_link(
            rho, c_lo, c_hi, first, "terminal", cell["terminal"], potential=potential, terminal_start=first
        )
        results.append(
            {
                "interval": f"[{c_lo}, {c_hi}]",
                "rho": str(rho),
                "prefix_certificate": "03_interval_7_9_to_1_prefix.json",
                "prefix_sha256": prefix_sha,
                "prefix_links_shared": prefix_links,
                "tail_certificate": "04_interval_7_9_to_1_tail.json",
                "tail_sha256": tail_sha,
                "startup_k": first,
                "bridges": tail - first,
                "uniform_descent_from": tail,
                "terminal_from": first,
                "ranks": {
                    "startup": {k: v["rank"] for k, v in s_info["ldlt"].items()},
                    "descent": {k: v["rank"] for k, v in d_info["ldlt"].items()},
                    "terminal": {k: v["rank"] for k, v in t_info["ldlt"].items()},
                },
            }
        )
    return results


def verify_all_underrelaxed_mid_and_gap() -> list[dict]:
    """Run all verifiers covering [1/3, 1]."""
    return [
        verify_interval_1_3_to_2_3(),
        verify_interval_2_3_to_7_9(),
        *verify_interval_7_9_to_1(),
    ]
