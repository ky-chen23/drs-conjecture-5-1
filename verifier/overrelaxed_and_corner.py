"""Exact rational verifiers for over-relaxed intervals [1, (1+sqrt(5))/2] up to r_*.

Uses ONLY Python standard library exact arithmetic (fractions.Fraction) and pivoted_ldlt_psd.
Zero external dependencies.
"""
from __future__ import annotations

from fractions import Fraction as Q

from verifier.bernstein_core import check_rational_fixed_horizon, verify_two_step_golden_corner
from verifier.pure_poly import MVPoly, mv_vars
from verifier.rational_core import load_cert, replay_potential_link, require


def verify_interval_1_to_6_5() -> dict:
    """Verify [1, 6/5] at rho = 11/6 across all integers N >= 2."""
    rho, lo, hi = Q(11, 6), Q(1), Q(6, 5)
    require((1 + rho) ** 2 > 8, "[1, 6/5]: rho does not exceed r_*")
    cert, sha = load_cert("05_interval_1_to_6_5.json")
    for n in range(2, 6):
        check_rational_fixed_horizon(f"N{n}", cert[f"direct-{n}"], lo, hi, rho)
    for kind, n in [("startup", 6), ("descent", 6), ("terminal", 1)]:
        replay_potential_link(rho, lo, hi, n, kind, cert[f"{kind}-{n}"])
    require(len(cert) == 7, "[1, 6/5]: unused keys in certificate bundle")
    return {
        "interval": "[1, 6/5]",
        "rho": str(rho),
        "certificate": "05_interval_1_to_6_5.json",
        "sha256": sha,
        "links_verified": 7,
    }


def verify_interval_6_5_to_7_5() -> dict:
    """Verify [6/5, 7/5] at rho = 11/6 across all integers N >= 2."""
    rho = Q(11, 6)
    require((1 + rho) ** 2 > 8, "[6/5, 7/5]: rho does not exceed r_*")
    cert, sha = load_cert("06_interval_6_5_to_7_5.json")
    groups = [
        ("6/5", "7/5", "direct", range(2, 6)),
        ("6/5", "7/5", "startup", [6]),
        ("13/10", "7/5", "startup", [7]),
        ("27/20", "7/5", "startup", [8]),
        ("6/5", "13/10", "descent", [6]),
        ("13/10", "27/20", "descent", [7]),
        ("6/5", "7/5", "descent", [8]),
        ("6/5", "7/5", "terminal", [1]),
    ]
    checked = 0
    for l_s, h_s, kind, ns in groups:
        lo, hi = Q(l_s), Q(h_s)
        for n in ns:
            key = f"{kind},11/6,{l_s},{h_s},{n}"
            if kind == "direct":
                check_rational_fixed_horizon(f"N{n}", cert[key], lo, hi, rho)
            else:
                replay_potential_link(rho, lo, hi, n, kind, cert[key])
            checked += 1
    require(checked == len(cert), "[6/5, 7/5]: unused keys in certificate bundle")
    return {
        "interval": "[6/5, 7/5]",
        "rho": str(rho),
        "certificate": "06_interval_6_5_to_7_5.json",
        "sha256": sha,
        "links_verified": checked,
    }


def verify_huber_kink_and_startup_obstruction() -> None:
    """Verify exact MVPoly Huber + |z| kink drift and 6th-iterate linear Huber startup cap."""
    # 0:k, 1:l, 2:r, 3:c, 4:d, 5:ax, 6:an, 7:ay, 8:u, 9:v
    k, l, r, c, d, ax, an, ay, u, v = mv_vars(10)
    tau = d - c
    # Clear factor 2*r in lin(z) = (2*r*c*z - c^2) / (2*r)
    lin_2r = lambda z: 2 * r * c * z - c * c

    def potential_2r(j, w_next, x, x_next, y, fy_2r):
        return (
            2 * r * w_next**2
            + 2 * r * j * l * (j * l + 2 - 2 * l) * d**2
            + 2 * j * (ax * lin_2r(x) + an * lin_2r(x_next) + ay * fy_2r + 2 * r * l * tau * y)
            + 4 * r * (u + j * v) * w_next * c
        )

    w = c + d
    left = potential_2r(k, w, d * (1 + l), d, l * d, lin_2r(l * d))
    right = potential_2r(k + 1, w - l * d, d, (1 - l) * d, MVPoly.const(10, 0), MVPoly.const(10, 0))
    jump = (right - left).subs({5: l - an - ay})
    # Since 2*r*jump was computed, coeff_var(0, 1) == 2*r*(ay*c^2/r - 2*v*l*d*c) = 2*ay*c^2 - 4*r*v*l*d*c
    require((jump.coeff_var(0, 1) - (2 * ay * c * c - 4 * r * v * l * d * c)).is_zero(),
            "Huber kink drift formula mismatch")
    require(not jump.coeff_var(0, 1).is_zero() and all(jump.coeff_var(0, p).is_zero() for p in range(2, 6)),
            "Huber kink jump degree mismatch")

    # 6th-iterate linear Huber startup cap: 0:kp, 1:lp, 2:rp, 3:zp
    kp, lp, rp, zp = mv_vars(4)
    wn = zp - kp * lp
    fy_2r = 2 * rp * (zp - (kp - 1) * lp - 2) - 1
    pot_2r = (
        2 * rp * wn**2
        + 2 * rp * kp * lp * (kp * lp + 2 - 2 * lp)
        + 2 * kp * lp * fy_2r
        - 2 * rp * wn
        + 4 * rp * (Q(7, 8) + kp * lp / 2)
        + 4 * rp
        - Q(3, 4) * rp * kp
    )
    cap_2r = 2 * rp * zp**2 - pot_2r
    expected_cap_2r = 2 * rp * zp + 2 * kp * lp + Q(3, 4) * rp * kp - Q(15, 2) * rp
    require((cap_2r - expected_cap_2r).is_zero(), "Linear Huber cap mismatch")

    # Substitute zp -> kp*lp + 1 + 1/rp (clear rp -> evaluate rp * cap_2r at zp_rp = kp*lp*rp + rp + 1)
    cap_min_2r2 = (
        2 * rp * (kp * lp * rp + rp + 1) + 2 * kp * lp * rp + Q(3, 4) * rp * rp * kp - Q(15, 2) * rp * rp
    )
    expected_min_2r2 = 2 * rp * (kp * lp * (rp + 1) + Q(3, 8) * rp * kp + 1 - Q(11, 4) * rp)
    require((cap_min_2r2 - expected_min_2r2).is_zero(), "Minimal linear Huber startup cap formula mismatch")

    # Exact rational checks at kp=6, lp=3/2, rp=9/5
    kp_v, lp_v, rp_v = Q(6), Q(3, 2), Q(9, 5)
    cap_min_val = kp_v * lp_v * (1 + 1 / rp_v) + Q(3, 8) * kp_v + 1 / rp_v - Q(11, 4)
    require(cap_min_val == Q(253, 18), "Minimal 6-step Huber cap != 253/18")
    zp_v = Q(12)
    cap_z12_val = zp_v + kp_v * lp_v / rp_v + Q(3, 8) * kp_v - Q(15, 4)
    require(cap_z12_val == Q(31, 2), "Concrete z=12 6-step Huber cap != 31/2")


def verify_interval_7_5_to_phi() -> dict:
    """Verify [7/5, (1+sqrt(5))/2] at rho = 373/204 across all integers N >= 2."""
    verify_huber_kink_and_startup_obstruction()
    rho = Q(373, 204)
    lo, split, hi = Q(7, 5), Q(37, 25), Q(81, 50)
    require((1 + rho) ** 2 > 8, "[7/5, phi]: rho does not exceed r_*")
    require((2 * split - 1) ** 2 < 5 < (2 * hi - 1) ** 2, "[7/5, phi]: split/hi do not bracket golden ratio")

    n2_golden = verify_two_step_golden_corner(rho, split, Q(5, 3))

    base_data, base_sha = load_cert("07_interval_7_5_to_phi_base.json")
    check_rational_fixed_horizon("N2", base_data["N2"], lo, split, rho)
    for n in (3, 4, 5):
        check_rational_fixed_horizon(f"N{n}", base_data[f"N{n}"], lo, hi, rho)
    for n in (6, 7):
        halves = [(lo, Q(3, 2)), (Q(3, 2), hi)]
        for (left, right), cert in zip(halves, base_data[f"N{n}"], strict=True):
            check_rational_fixed_horizon(f"N{n}", cert, left, right, rho)

    replay_potential_link(rho, lo, hi, 1, "terminal", base_data["terminal"])
    replay_potential_link(rho, lo, hi, 64, "descent", base_data["descent"])
    require(set(base_data["bridge"]) == {str(k) for k in range(45, 64)}, "[7/5, phi]: common bridge keys mismatch")
    for k in range(63, 44, -1):
        step = base_data["bridge"][str(k)]
        require(Q(step["delta"]) == 0 and Q(step["next_delta"]) == 0, f"[7/5, phi]: expected zero delta at k={k}")
        replay_potential_link(rho, lo, hi, k, "bridge", step["cert"], Q(0), Q(0))

    split_data, split_sha = load_cert("08_interval_7_5_to_phi_split.json")
    mid, right = Q(3, 2), Q(39, 25)
    for n, ends in [(8, [lo, mid, hi]), (9, [lo, mid, right, hi])]:
        for lower, upper, cert in zip(ends[:-1], ends[1:], split_data[f"N{n}"], strict=True):
            check_rational_fixed_horizon(f"N{n}", cert, lower, upper, rho)

    cells = [lo, Q(29, 20), mid, right, hi]
    cell_deltas = {}
    for lower, upper, cell in zip(cells[:-1], cells[1:], split_data["cells"], strict=True):
        require((lower, upper) == (Q(cell["lo"]), Q(cell["hi"])), "[7/5, phi]: split cell bounds mismatch")
        delta = Q(0)
        for k in range(44, 9, -1):
            step = cell["links"][str(k)]
            require(Q(step["next_delta"]) == delta, f"[{lower},{upper}] k={k}: next_delta mismatch")
            current = Q(step["delta"])
            require(current >= 0, f"[{lower},{upper}] k={k}: negative delta")
            replay_potential_link(rho, lower, upper, k, "bridge", step["cert"], current, delta, include_g_minimum=True)
            delta = current
        startup = cell["startup"]
        require(startup["k"] == 10 and startup["retained"] == 1, f"[{lower},{upper}]: unexpected startup metadata")
        replay_potential_link(rho, lower, upper, 10, "startup", startup["cert"], delta, include_g_minimum=True)
        cell_deltas[f"[{lower}, {upper}]"] = str(delta)

    return {
        "interval": "[7/5, (1+sqrt(5))/2]",
        "rho": str(rho),
        "n2_golden_block": n2_golden,
        "base_certificate": "07_interval_7_5_to_phi_base.json",
        "base_sha256": base_sha,
        "split_certificate": "08_interval_7_5_to_phi_split.json",
        "split_sha256": split_sha,
        "split_cell_delta_10": cell_deltas,
        "uniform_descent_from": 64,
        "terminal_from": 1,
    }


def verify_all_overrelaxed_and_corner() -> list[dict]:
    """Run all verifiers covering [1, (1+sqrt(5))/2]."""
    return [
        verify_interval_1_to_6_5(),
        verify_interval_6_5_to_7_5(),
        verify_interval_7_5_to_phi(),
    ]
