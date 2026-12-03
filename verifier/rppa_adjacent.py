"""Exact coefficient check for the three row inequalities in proof/04_rppa_adjacent.md.

Run from the repository root with python -B -m verifier.rppa_adjacent.
"""
from verifier.pure_poly import mv_vars
from verifier.rational_core import require


def verify_row_margins():
    x, y, z = mv_vars(3)
    # Homogenize in lambda = num / den. A and C below are scaled by den,
    # while E and delta are scaled by den**2.
    # As z runs from zero to infinity, lambda runs from 1 to 13/8.
    num, den = 8 + 13 * z, 8 + 8 * z
    counts = {}
    for kind, i, n in (("first", 1, 4 + y),
                       ("interior", 2 + x, 4 + x + y),
                       ("last", 3 + x, 4 + x)):
        def a(j):
            return j * (den + (j - 1) * num)

        def c(j):
            return den + (2 * n - 1 - 2 * j) * num

        def delta(j):
            return a(j) * c(j - 1) - a(j - 1) * c(j)

        e = (num - den) * i * (den + (2 * n - 1 - i) * num)
        left = c(i - 1) if kind == "first" else c(i - 1) + c(i)
        margin = c(i) * delta(i) - e * left
        if kind != "last":
            margin = margin * delta(i + 1) - e * (c(i + 1) + c(i)) * delta(i)
        require(margin.terms.get((0, 0, 0), 0) > 0, f"{kind}: constant term")
        require(all(v > 0 for v in margin.terms.values()), f"{kind}: negative coefficient")
        counts[kind] = len(margin.terms)
    return counts


if __name__ == "__main__":
    print("Positive coefficients in RPPA row margins:", verify_row_margins())
