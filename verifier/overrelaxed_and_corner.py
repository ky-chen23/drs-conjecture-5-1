"""Whole-interval rational certificate replay from step 7."""
from fractions import Fraction as Q

from verifier.bernstein_core import check_rational_fixed_horizon
from verifier.rational_core import load_cert, replay_potential_link, require, FVAL_ZERO


LOW, HIGH, RHO = Q(1), Q(81, 50), Q(373, 204)
BUNDLE = "02_overrelaxed_1_to_phi.json"


def potential_coefficients():
    # Numerators over 64 at the two endpoints, in the kernel's seven-feature order.
    # The first row is the constant in k and the second is the coefficient of k.
    left = [(-64, 0, 0, -443, 101, -159, 1091), (0, 0, 0, 139, -26, 26, -200)]
    right = [(-64, -19, 0, -525, 149, -109, 1760), (0, 0, 0, 197, -25, 25, -337)]
    coeff = [[] for _ in left[0]]
    for left_row, right_row in zip(left, right, strict=True):
        for feature, a, b in zip(coeff, left_row, right_row, strict=True):
            slope = Q(b - a, 64) / (HIGH - LOW)
            feature.append([Q(a, 64) - LOW * slope, slope])
    return coeff


def verify_all_overrelaxed_and_corner() -> dict:
    data, digest = load_cert(BUNDLE)
    names = [f"N{n}" for n in range(3, 7)]
    links = ("startup", "descent", "terminal")
    require(set(data) == set(names + list(links)), f"Unexpected certificate inventory in {BUNDLE}")
    reports = {name: check_rational_fixed_horizon(name, data[name], LOW, HIGH, RHO,
                                                  eliminate_initial_point=True) for name in names}
    potential_spec = (potential_coefficients(), FVAL_ZERO)
    for kind in links:
        base = 1 if kind == "terminal" else 7
        reports[kind] = replay_potential_link(
            RHO, LOW, HIGH, base, kind, data[kind], potential=potential_spec,
            include_g_minimum=True, terminal_start=1, omit_next_smooth_output=False)
    return {"bundle": BUNDLE, "sha256": digest, "rho": str(RHO), "interval": [str(LOW), str(HIGH)],
            "certificate_count": len(reports), "certificates": reports}
