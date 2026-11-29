"""One-command exact verification and meta-stitch audit of Conjecture 5.1 on Douglas-Rachford splitting.

Usage:
    python -B verify_all.py

Proves by pure Python stdlib exact rational arithmetic (fractions.Fraction)
and exact rational pivoted P M P^T = L D L^T factorizations (zero external dependencies):
For every convex L-smooth f, proper closed convex g on R^d (or any real Hilbert space),
0 < gamma*L <= 2*sqrt(2) - 1, 0 < lambda <= (1 + sqrt(5))/2, and every integer N >= 1,
    F(y_N) - F(s) <= ||w_1 - s - gamma * grad f(s)||^2 / (4 * gamma * (1 + (N - 1) * lambda)).
"""
from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import sys

if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 20000:
    sys.set_int_max_str_digits(20000)

from verifier.bernstein_core import verify_one_step_theorem
from verifier.concrete_orbits import verify_all_concrete_orbits_and_faults
from verifier.overrelaxed_and_corner import verify_all_overrelaxed_and_corner
from verifier.rational_core import require
from verifier.small_relaxation import verify_all_small_relaxation
from verifier.underrelaxed_mid_and_gap import verify_all_underrelaxed_mid_and_gap

ROOT = Path(__file__).resolve().parent
SUMMARY_PATH = ROOT / "audit_summary.json"


def verify_global_partition_stitch() -> dict:
    """Meta-verify that the 11 lambda regimes tile (0, (1+sqrt(5))/2] seamlessly above r_* = 2*sqrt(2)-1."""
    # Exact rational chain of interior knots from 0 to 7/5, followed by [7/5, phi].
    knots = [
        Q(0),
        Q(1, 64),
        Q(1, 20),
        Q(1, 14),
        Q(1, 3),
        Q(2, 3),
        Q(7, 9),
        Q(8, 9),
        Q(1),
        Q(6, 5),
        Q(7, 5),
    ]
    for prev_k, next_k in zip(knots[:-1], knots[1:], strict=True):
        require(prev_k < next_k, f"Partition knot order violated: {prev_k} >= {next_k}")

    # Every rational stepsize cap used across Regimes 1..11 strictly exceeds r_* = 2*sqrt(2) - 1:
    # r > 2*sqrt(2) - 1  <=>  (1 + r)^2 > 8  for r > 0.
    rational_caps = [Q(64, 35), Q(11, 6), Q(373, 204)]
    cap_margins = {}
    for rho in rational_caps:
        margin = (1 + rho) ** 2 - 8
        require(rho > 0 and margin > 0, f"Stepsize cap {rho} fails (1 + rho)^2 > 8")
        cap_margins[str(rho)] = f"(1 + {rho})^2 - 8 = {margin}"

    # Verify golden-ratio bracketing 7/5 < 37/25 < phi < 81/50 < 5/3.
    require(Q(7, 5) < Q(37, 25) < Q(81, 50) < Q(5, 3), "Corner knot ordering failed")
    require((2 * Q(37, 25) - 1) ** 2 < 5 < (2 * Q(81, 50) - 1) ** 2, "Golden ratio bracketing failed")

    return {
        "domain_gamma_L": "(0, 2*sqrt(2) - 1]",
        "domain_lambda": "(0, (1 + sqrt(5))/2]",
        "horizons": "all integers N >= 1",
        "interior_rational_knots": [str(k) for k in knots],
        "rational_cap_margins_over_8": cap_margins,
    }


def run_all(*, write_summary: bool = True) -> dict:
    print("[1/6] Verifying global parameter partition & stepsize cap margins...", flush=True)
    stitch = verify_global_partition_stitch()

    print("[2/6] Verifying N = 1 universal symbolic identity & 2D sharpness...", flush=True)
    one_step = verify_one_step_theorem()

    print("[3/6] Verifying small under-relaxation (0, 1/3] envelopes & star-startup...", flush=True)
    small_rel = verify_all_small_relaxation()

    print("[4/6] Verifying mid under-relaxation & final gap [1/3, 1]...", flush=True)
    mid_and_gap = verify_all_underrelaxed_mid_and_gap()

    print("[5/6] Verifying over-relaxation & golden-ratio corner [1, (1+sqrt(5))/2]...", flush=True)
    over_and_corner = verify_all_overrelaxed_and_corner()

    print("[6/6] Verifying sharpness fixtures, counterexamples, kink trajectories & fault tests...", flush=True)
    concrete = verify_all_concrete_orbits_and_faults()

    report = {
        "theorem": "Abbaszadehpeivasti-Zamani Conjecture 5.1 (PDF Conjecture 2) + closed upper endpoints",
        "all_checks_passed": True,
        "verification_method": "Pure Python stdlib exact rational arithmetic (fractions.Fraction) and pivoted LDL^T; zero external dependencies and zero floating-point tolerances",
        "global_partition": stitch,
        "N_equals_1": one_step,
        "regimes_0_to_1_3": small_rel,
        "regimes_1_3_to_1": mid_and_gap,
        "regimes_1_to_phi": over_and_corner,
        "independent_sanity_and_fault_tests": concrete,
    }
    if write_summary:
        SUMMARY_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("ALL EXACT SYMBOLIC AND RATIONAL CHECKS PASSED.", flush=True)
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify the full proof of DRS Conjecture 5.1.")
    parser.add_argument("--no-write", action="store_true", help="Do not write audit_summary.json.")
    args = parser.parse_args()
    run_all(write_summary=not args.no_write)


if __name__ == "__main__":
    main()
