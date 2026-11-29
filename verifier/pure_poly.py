"""Pure-stdlib exact polynomial, rational-function, Q(sqrt(2)), and sparse multivariate algebra.

Uses ONLY Python standard library modules (`fractions.Fraction`, `math.comb`).
Zero external dependencies and zero floating-point arithmetic.
"""
from __future__ import annotations

from fractions import Fraction as Q
from math import comb

from verifier.rational_core import require


# ---------------------------------------------------------------------------
# Univariate polynomials over Q (ascending powers: [c_0, c_1, ..., c_d])
# ---------------------------------------------------------------------------

def p_trim(p: list[Q]) -> list[Q]:
    out = [Q(c) for c in p]
    while out and out[-1] == 0:
        out.pop()
    return out


def p_deg(p: list[Q]) -> int:
    t = p_trim(p)
    return len(t) - 1 if t else -1


def p_from_desc(coeffs: list[str | int | Q]) -> list[Q]:
    """Convert descending-degree coefficient list into trimmed ascending Q list."""
    return p_trim([Q(c) for c in reversed(coeffs)])


def p_eval(p: list[Q], x: Q) -> Q:
    acc = Q(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def p_add(a: list[Q], b: list[Q]) -> list[Q]:
    n = max(len(a), len(b))
    res = [Q(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    return p_trim(res)


def p_sub(a: list[Q], b: list[Q]) -> list[Q]:
    n = max(len(a), len(b))
    res = [Q(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] -= c
    return p_trim(res)


def p_scale(c: Q, a: list[Q]) -> list[Q]:
    if c == 0:
        return []
    return p_trim([c * x for x in a])


def p_mul(a: list[Q], b: list[Q]) -> list[Q]:
    a = p_trim(a)
    b = p_trim(b)
    if not a or not b:
        return []
    res = [Q(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return p_trim(res)


def p_divmod(a: list[Q], b: list[Q]) -> tuple[list[Q], list[Q]]:
    rem = p_trim(a)
    b = p_trim(b)
    require(bool(b), "Polynomial division by zero")
    db = len(b) - 1
    lc_b = b[-1]
    if len(rem) - 1 < db:
        return [], rem
    q = [Q(0)] * (len(rem) - db)
    while rem and len(rem) - 1 >= db:
        shift = len(rem) - 1 - db
        fac = rem[-1] / lc_b
        q[shift] = fac
        for j, cb in enumerate(b):
            rem[shift + j] -= fac * cb
        rem = p_trim(rem)
    return p_trim(q), rem


def p_exact_div(a: list[Q], b: list[Q]) -> list[Q]:
    q, rem = p_divmod(a, b)
    require(not rem, "Expected exact polynomial division, got nonzero remainder")
    return q


def p_monic(a: list[Q]) -> list[Q]:
    a = p_trim(a)
    if not a:
        return []
    lc = a[-1]
    return [c / lc for c in a]


def p_gcd(a: list[Q], b: list[Q]) -> list[Q]:
    a = p_monic(a)
    b = p_monic(b)
    while b:
        _, rem = p_divmod(a, b)
        a, b = b, p_monic(rem)
    return a


def p_lcm(a: list[Q], b: list[Q]) -> list[Q]:
    a = p_monic(a)
    b = p_monic(b)
    if not a or not b:
        return []
    return p_monic(p_mul(p_exact_div(a, p_gcd(a, b)), b))


def p_lcm_list(polys: list[list[Q]]) -> list[Q]:
    acc = [Q(1)]
    for p in polys:
        acc = p_lcm(acc, p)
    return acc


def p_deriv(p: list[Q]) -> list[Q]:
    return p_trim([Q(i) * c for i, c in enumerate(p) if i > 0])


def p_compose_affine(p: list[Q], a: Q, b: Q) -> list[Q]:
    """Return polynomial q(s) = p(a + b * s)."""
    lin = p_trim([a, b])
    acc: list[Q] = []
    for c in reversed(p):
        acc = p_add(p_mul(acc, lin), [c] if c != 0 else [])
    return acc


def p_bernstein_unit(p: list[Q], deg: int | None = None) -> list[Q]:
    """Convert p(s) = sum_{k<=d} A_k s^k on s in [0, 1] to Bernstein control coefficients."""
    t = p_trim(p)
    d = max(0, len(t) - 1) if deg is None else deg
    require(len(t) - 1 <= d, f"Bernstein degree {d} < polynomial degree {len(t) - 1}")
    a = t + [Q(0)] * (d + 1 - len(t))
    return [sum((a[k] * Q(comb(j, k), comb(d, k)) for k in range(j + 1)), Q(0)) for j in range(d + 1)]


def p_bernstein_interval(p: list[Q], lo: Q, hi: Q, deg: int | None = None) -> list[Q]:
    """Return exact Bernstein control coefficients of p(lam) on lam in [lo, hi]."""
    return p_bernstein_unit(p_compose_affine(p, lo, hi - lo), deg=deg)


# ---------------------------------------------------------------------------
# Univariate rational functions num(x) / den(x) over Q
# ---------------------------------------------------------------------------

def rf_make(num: list[Q], den: list[Q] | None = None) -> tuple[list[Q], list[Q]]:
    if den is None:
        return p_trim(num), [Q(1)]
    n = p_trim(num)
    d = p_trim(den)
    require(bool(d), "Rational function division by zero")
    if not n:
        return [], [Q(1)]
    g = p_gcd(n, d)
    n = p_exact_div(n, g)
    d = p_exact_div(d, g)
    lc = d[-1]
    n = p_scale(Q(1) / lc, n)
    d = p_scale(Q(1) / lc, d)
    return n, d


def rf_add(a: tuple[list[Q], list[Q]], b: tuple[list[Q], list[Q]]) -> tuple[list[Q], list[Q]]:
    return rf_make(p_add(p_mul(a[0], b[1]), p_mul(b[0], a[1])), p_mul(a[1], b[1]))


def rf_sub(a: tuple[list[Q], list[Q]], b: tuple[list[Q], list[Q]]) -> tuple[list[Q], list[Q]]:
    return rf_make(p_sub(p_mul(a[0], b[1]), p_mul(b[0], a[1])), p_mul(a[1], b[1]))


def rf_mul(a: tuple[list[Q], list[Q]], b: tuple[list[Q], list[Q]]) -> tuple[list[Q], list[Q]]:
    return rf_make(p_mul(a[0], b[0]), p_mul(a[1], b[1]))


def rf_div(a: tuple[list[Q], list[Q]], b: tuple[list[Q], list[Q]]) -> tuple[list[Q], list[Q]]:
    require(bool(b[0]), "Rational function division by zero numerator")
    return rf_make(p_mul(a[0], b[1]), p_mul(a[1], b[0]))


def rf_neg(a: tuple[list[Q], list[Q]]) -> tuple[list[Q], list[Q]]:
    return p_scale(Q(-1), a[0]), a[1]


# ---------------------------------------------------------------------------
# Exact field Q(sqrt(2)): a + b * sqrt(2)
# ---------------------------------------------------------------------------

class QSqrt2:
    __slots__ = ("a", "b")

    def __init__(self, a: Q | int = 0, b: Q | int = 0) -> None:
        self.a = Q(a)
        self.b = Q(b)

    def __add__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        o = other if isinstance(other, QSqrt2) else QSqrt2(other, 0)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __radd__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        return self.__add__(other)

    def __sub__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        o = other if isinstance(other, QSqrt2) else QSqrt2(other, 0)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        o = other if isinstance(other, QSqrt2) else QSqrt2(other, 0)
        return QSqrt2(o.a - self.a, o.b - self.b)

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        o = other if isinstance(other, QSqrt2) else QSqrt2(other, 0)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        return self.__mul__(other)

    def __truediv__(self, other: QSqrt2 | Q | int) -> QSqrt2:
        o = other if isinstance(other, QSqrt2) else QSqrt2(other, 0)
        norm = o.a * o.a - 2 * o.b * o.b
        require(norm != 0, "QSqrt2 division by zero")
        return QSqrt2((self.a * o.a - 2 * self.b * o.b) / norm, (self.b * o.a - self.a * o.b) / norm)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Q)):
            return self.a == Q(other) and self.b == 0
        if isinstance(other, QSqrt2):
            return self.a == other.a and self.b == other.b
        return False

    def is_pos(self) -> bool:
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return False
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > 2 * b * b
        return 2 * b * b > a * a


# ---------------------------------------------------------------------------
# Sparse exact multivariate polynomials over Q
# ---------------------------------------------------------------------------

class MVPoly:
    """Sparse exact multivariate polynomial over Q with fixed variable count."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], Q] | None = None) -> None:
        self.nvars = nvars
        self.terms = {m: c for m, c in (terms or {}).items() if c != 0}

    @classmethod
    def const(cls, nvars: int, val: Q | int) -> MVPoly:
        v = Q(val)
        return cls(nvars, {(0,) * nvars: v} if v != 0 else {})

    @classmethod
    def var(cls, nvars: int, idx: int) -> MVPoly:
        exp = [0] * nvars
        exp[idx] = 1
        return cls(nvars, {tuple(exp): Q(1)})

    def _coerce(self, other: MVPoly | Q | int) -> MVPoly:
        if isinstance(other, MVPoly):
            require(other.nvars == self.nvars, "MVPoly variable count mismatch")
            return other
        return MVPoly.const(self.nvars, other)

    def __add__(self, other: MVPoly | Q | int) -> MVPoly:
        o = self._coerce(other)
        out = dict(self.terms)
        for m, c in o.terms.items():
            out[m] = out.get(m, Q(0)) + c
        return MVPoly(self.nvars, out)

    def __radd__(self, other: MVPoly | Q | int) -> MVPoly:
        return self.__add__(other)

    def __sub__(self, other: MVPoly | Q | int) -> MVPoly:
        o = self._coerce(other)
        out = dict(self.terms)
        for m, c in o.terms.items():
            out[m] = out.get(m, Q(0)) - c
        return MVPoly(self.nvars, out)

    def __rsub__(self, other: MVPoly | Q | int) -> MVPoly:
        return self._coerce(other).__sub__(self)

    def __neg__(self) -> MVPoly:
        return MVPoly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __mul__(self, other: MVPoly | Q | int) -> MVPoly:
        o = self._coerce(other)
        if not self.terms or not o.terms:
            return MVPoly(self.nvars)
        out: dict[tuple[int, ...], Q] = {}
        n = self.nvars
        for m1, c1 in self.terms.items():
            for m2, c2 in o.terms.items():
                m = tuple(m1[i] + m2[i] for i in range(n))
                out[m] = out.get(m, Q(0)) + c1 * c2
        return MVPoly(n, out)

    def __rmul__(self, other: MVPoly | Q | int) -> MVPoly:
        return self.__mul__(other)

    def __pow__(self, power: int) -> MVPoly:
        require(power >= 0, "Negative power in MVPoly")
        res = MVPoly.const(self.nvars, 1)
        for _ in range(power):
            res = res * self
        return res

    def __truediv__(self, scalar: Q | int) -> MVPoly:
        s = Q(scalar)
        require(s != 0, "MVPoly scalar division by zero")
        return MVPoly(self.nvars, {m: c / s for m, c in self.terms.items()})

    def is_zero(self) -> bool:
        return not self.terms

    def subs(self, mapping: dict[int, MVPoly | Q | int]) -> MVPoly:
        res = MVPoly(self.nvars)
        pows: dict[tuple[int, int], MVPoly] = {}
        for m, c in self.terms.items():
            term = MVPoly.const(self.nvars, c)
            for idx, exp in enumerate(m):
                if exp == 0:
                    continue
                if idx in mapping:
                    key = (idx, exp)
                    if key not in pows:
                        pows[key] = self._coerce(mapping[idx]) ** exp
                    term = term * pows[key]
                else:
                    term = term * (MVPoly.var(self.nvars, idx) ** exp)
            res = res + term
        return res

    def diff(self, idx: int) -> MVPoly:
        out: dict[tuple[int, ...], Q] = {}
        for m, c in self.terms.items():
            if m[idx] > 0:
                nm = list(m)
                nm[idx] -= 1
                out[tuple(nm)] = c * m[idx]
        return MVPoly(self.nvars, out)

    def coeff_var(self, idx: int, power: int) -> MVPoly:
        out: dict[tuple[int, ...], Q] = {}
        for m, c in self.terms.items():
            if m[idx] == power:
                nm = list(m)
                nm[idx] = 0
                out[tuple(nm)] = c
        return MVPoly(self.nvars, out)


def mv_vars(count: int) -> list[MVPoly]:
    return [MVPoly.var(count, i) for i in range(count)]
