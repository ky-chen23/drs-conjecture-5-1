"""Whole-interval rational certificate replay from step 8."""
from fractions import Fraction as Q

from verifier.bernstein_core import check_rational_fixed_horizon
from verifier.rational_core import load_cert, replay_potential_link, require


LOW, HIGH, RHO = Q(1, 3), Q(1), Q(373, 204)
BUNDLE = "01_underrelaxed_1_3_to_1.json"


def potential():
    # For each feature, the two affine polynomials in lambda multiply 1 and k.
    coeff = [
        ((Q(-9, 32), 0), (0, 0)),
        ((Q(1, 16), Q(-3, 16)), (0, 0)),
        ((0, Q(23, 16)), (0, Q(1, 32))),
        ((0, Q(-65, 16)), (0, Q(55, 32))),
        ((Q(1, 32), Q(45, 16)), (Q(1, 64), Q(-9, 16))),
        ((Q(-1, 64), Q(-249, 64)), (Q(19, 64), Q(9, 16))),
        ((Q(263, 128), Q(459, 128)), (Q(29, 8), Q(-123, 64))),
    ]
    alpha = Q(5, 16)
    shifts = [((0, 0), (-alpha, 1)), ((0, 0), (alpha, 0)), ((0, 0), (0, -1))]
    return coeff, shifts


def verify_all_underrelaxed_mid_and_gap() -> dict:
    data, digest = load_cert(BUNDLE)
    names = [f"N{n}" for n in range(3, 8)]
    links = ("startup", "descent", "terminal")
    require(set(data) == set(names + list(links)), f"Unexpected certificate inventory in {BUNDLE}")
    reports = {name: check_rational_fixed_horizon(name, data[name], LOW, HIGH, RHO,
                                                  eliminate_initial_point=True) for name in names}
    potential_spec = potential()
    for kind in links:
        reports[kind] = replay_potential_link(
            RHO, LOW, HIGH, 8, kind, data[kind], potential=potential_spec,
            include_g_minimum=True, terminal_start=8, omit_next_smooth_output=kind == "descent")
    return {"bundle": BUNDLE, "sha256": digest, "rho": str(RHO), "interval": [str(LOW), str(HIGH)],
            "certificate_count": len(reports), "certificates": reports}
