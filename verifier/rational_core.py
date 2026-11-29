"""Pure-stdlib exact rational trajectory model, polynomial extractor, and LDL^T verifier.

Uses ONLY the Python standard library (fractions.Fraction, hashlib, json, pathlib, sys).
Contains zero floating-point solver tolerances and zero external dependencies.
"""
from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import sys

if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 20000:
    sys.set_int_max_str_digits(20000)

CERT_DIR = Path(__file__).resolve().parents[1] / "certificates"
HALF = Q(1, 2)


class VerificationError(AssertionError):
    """Raised when any exact algebraic or positivity requirement fails."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def load_cert(filename: str) -> tuple[dict, str]:
    path = CERT_DIR / filename
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    return json.loads(raw.decode("utf-8")), digest


# Shared function-value redistribution coefficients:
# replaces 2*k*lambda*f(y_k) with 2*k*[(lambda - 1/2)*f(x_k) + (1/2)*f(x_{k+1})].
FVAL_SHARED = [
    [[Q(0), Q(0)], [Q(-1, 2), Q(1)]],
    [[Q(0), Q(0)], [Q(1, 2), Q(0)]],
    [[Q(0), Q(0)], [Q(0), Q(-1)]],
]

FVAL_ZERO = [
    [[Q(0), Q(0)], [Q(0), Q(0)]],
    [[Q(0), Q(0)], [Q(0), Q(0)]],
    [[Q(0), Q(0)], [Q(0), Q(0)]],
]

# Base 7-feature over-relaxed potential coefficients (extended linearly in lambda on feature F_2):
U_OVERRELAXED_COEFF = [
    [[Q(-1, 2), Q(0)], [Q(0), Q(0)]],
    [[Q(-1, 8), Q(0)], [Q(0), Q(0)]],
    [[Q(7, 8), Q(0)], [Q(0), Q(1, 2)]],
    [[Q(-23, 8), Q(0)], [Q(3, 2), Q(0)]],
    [[Q(2), Q(0)], [Q(-3, 8), Q(0)]],
    [[Q(-15, 8), Q(0)], [Q(3, 8), Q(0)]],
    [[Q(17, 4), Q(0)], [Q(0), Q(0)]],
]


def vzero(n: int) -> list[Q]:
    return [Q(0)] * n


def vbasis(n: int, i: int) -> list[Q]:
    v = [Q(0)] * n
    v[i] = Q(1)
    return v


def vadd(a: list[Q], b: list[Q]) -> list[Q]:
    return [x + y for x, y in zip(a, b, strict=True)]


def vsub(a: list[Q], b: list[Q]) -> list[Q]:
    return [x - y for x, y in zip(a, b, strict=True)]


def vscale(c: Q, a: list[Q]) -> list[Q]:
    return [c * x for x in a]


def dot(a: list[Q], b: list[Q]) -> Q:
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def mzero(n: int) -> list[list[Q]]:
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def outer(u: list[Q], v: list[Q]) -> list[list[Q]]:
    return [[x * y for y in v] for x in u]


def sym_outer(u: list[Q], v: list[Q]) -> list[list[Q]]:
    n = len(u)
    return [[(u[i] * v[j] + u[j] * v[i]) / 2 for j in range(n)] for i in range(n)]


def madd(A: list[list[Q]], B: list[list[Q]]) -> list[list[Q]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def msub(A: list[list[Q]], B: list[list[Q]]) -> list[list[Q]]:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def m_add_scaled(A: list[list[Q]], c: Q, B: list[list[Q]]) -> list[list[Q]]:
    if c == 0:
        return A
    n = len(A)
    return [[A[i][j] + c * B[i][j] for j in range(n)] for i in range(n)]


def mscale(c: Q, A: list[list[Q]]) -> list[list[Q]]:
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def blk(M: list[list[Q]], dim: int, p: int, q: int) -> list[list[Q]]:
    return [[M[p * dim + i][q * dim + j] for j in range(dim)] for i in range(dim)]


def sym2(X: list[list[Q]]) -> list[list[Q]]:
    n = len(X)
    return [[X[i][j] + X[j][i] for j in range(n)] for i in range(n)]


def parse_mat(str_mat: list[list[str]]) -> list[list[Q]]:
    return [[Q(x) for x in row] for row in str_mat]


def pivoted_ldlt_psd(A: list[list[Q]], label: str) -> dict:
    """Exact rational pivoted P A P^T = L D L^T positive-semidefiniteness verification."""
    n = len(A)
    for i in range(n):
        require(len(A[i]) == n, f"{label}: non-square matrix row {i}")
        for j in range(i + 1, n):
            require(A[i][j] == A[j][i], f"{label}: matrix not symmetric at ({i},{j})")

    work = [row[:] for row in A]
    perm = list(range(n))
    L = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Q(0)] * n

    for k in range(n):
        best_p = max(range(k, n), key=lambda i: work[i][i])
        require(work[best_p][best_p] >= 0, f"{label}: negative pivot {work[best_p][best_p]} at step {k}")
        if best_p != k:
            perm[k], perm[best_p] = perm[best_p], perm[k]
            work[k], work[best_p] = work[best_p], work[k]
            for row in work:
                row[k], row[best_p] = row[best_p], row[k]
            for j in range(k):
                L[k][j], L[best_p][j] = L[best_p][j], L[k][j]

        piv = work[k][k]
        if piv == 0:
            for i in range(k, n):
                for j in range(k, n):
                    require(work[i][j] == 0, f"{label}: nonzero entry {work[i][j]} under zero pivot")
            break

        D[k] = piv
        for i in range(k + 1, n):
            L[i][k] = work[i][k] / piv
        for i in range(k + 1, n):
            lik = L[i][k]
            if lik == 0:
                continue
            for j in range(i, n):
                if L[j][k] != 0:
                    work[i][j] -= lik * L[j][k] * piv
                    work[j][i] = work[i][j]

    for i in range(n):
        for j in range(i, n):
            lhs = A[perm[i]][perm[j]]
            rhs = sum((L[i][m] * D[m] * L[j][m] for m in range(i + 1)), Q(0))
            require(lhs == rhs, f"{label}: LDL^T reconstruction mismatch at ({i},{j})")

    rank = sum(1 for d in D if d > 0)
    return {"size": n, "rank": rank}


def build_local_model_s(
    steps: int,
    smooth_quad: Q,
    lam0: Q,
    dlam: Q,
    *,
    include_g_minimum: bool = False,
) -> tuple[int, int, list[tuple[str, list[Q], list[list[Q]], list[list[Q]]]], list[dict]]:
    """Build exact half-step normalized local DRS model parameterized by lambda = lam0 + dlam*s."""
    dim = 3 * steps + 2
    nv = 3 * steps + 1
    w = vbasis(dim, 0)
    aa = [vbasis(dim, 1 + i) for i in range(steps + 1)]
    xi = [vbasis(dim, 2 + steps + i) for i in range(steps)]
    cc = [vbasis(dim, 2 + 2 * steps + i) for i in range(steps)]
    fx = [vbasis(nv, i) for i in range(steps + 1)]
    fy = [vbasis(nv, steps + 1 + i) for i in range(steps)]
    gy = [vbasis(nv, 2 * steps + 1 + i) for i in range(steps)]

    fp = {"s": (vzero(dim), vzero(dim), vzero(dim), vzero(nv))}
    gp = {"s": (vzero(dim), vzero(dim), vzero(dim), vzero(nv))}
    st0, st1 = w[:], vzero(dim)
    states = []
    for i in range(steps):
        x0, x1 = vsub(st0, vscale(HALF, aa[i])), st1[:]
        y0 = vsub(vsub(vscale(Q(2), x0), st0), vscale(HALF, xi[i]))
        y1 = vsub(vscale(Q(2), x1), st1)
        d = vsub(x0, y0)
        wn0 = vsub(st0, vscale(lam0, d))
        wn1 = vsub(st1, vscale(dlam, d))
        fp[f"X{i}"] = (x0, x1, aa[i], fx[i])
        fp[f"Y{i}"] = (y0, y1, cc[i], fy[i])
        gp[f"Y{i}"] = (y0, y1, xi[i], gy[i])
        states.append(
            {
                "wn": (wn0, wn1),
                "d": d,
                "b": vscale(HALF, aa[i + 1]),
                "v": vscale(HALF, vsub(aa[i + 1], aa[i])),
                "h": vscale(HALF, vadd(fy[i], gy[i])),
                "fx_cur": fx[i],
                "fx_nxt": fx[i + 1],
                "fy": fy[i],
            }
        )
        st0, st1 = wn0, wn1

    fp[f"X{steps}"] = (vsub(st0, vscale(HALF, aa[steps])), st1[:], aa[steps], fx[steps])

    rows = []
    for kind, pts in [("f", fp), ("g", gp)]:
        for ln, (xl0, xl1, gl, fl) in pts.items():
            for rn, (xr0, xr1, gr, fr) in pts.items():
                if ln == rn or (kind == "g" and rn == "s" and not include_g_minimum):
                    continue
                fvec = vsub(fl, fr)
                A0 = mscale(Q(-1), sym_outer(gr, vsub(xl0, xr0)))
                if kind == "f":
                    dg = vsub(gl, gr)
                    A0 = m_add_scaled(A0, -smooth_quad, outer(dg, dg))
                A1 = mscale(Q(-1), sym_outer(gr, vsub(xl1, xr1)))
                rows.append((f"{kind}:{ln}:{rn}", fvec, A0, A1))
    return dim, nv, rows, states


def eval_U_s_at_k(
    st: dict,
    k_val: int,
    lam0: Q,
    dlam: Q,
    coeff_lam: list,
    fval_lam: list,
) -> tuple[dict[int, list[Q]], dict[int, list[list[Q]]]]:
    """Evaluate exact s-polynomial coefficients {0, 1, 2} of U_{k_val}(lam0 + dlam*s)."""
    wn0, wn1 = st["wn"]
    d, b, v = st["d"], st["b"], st["v"]
    dim = len(d)
    nv = len(st["h"])
    F = {0: vzero(nv), 1: vzero(nv), 2: vzero(nv)}
    A = {0: mzero(dim), 1: mzero(dim), 2: mzero(dim)}

    A[0] = m_add_scaled(A[0], Q(1), outer(wn0, wn0))
    A[1] = m_add_scaled(A[1], Q(2), sym_outer(wn0, wn1))
    A[2] = m_add_scaled(A[2], Q(1), outer(wn1, wn1))

    F[0] = vadd(F[0], vscale(2 * k_val * lam0, st["h"]))
    F[1] = vadd(F[1], vscale(2 * k_val * dlam, st["h"]))

    dd = outer(d, d)
    c0_f = k_val * lam0
    c1_f = k_val * dlam
    g0_f = k_val * lam0 + 2 - 2 * lam0
    g1_f = (k_val - 2) * dlam
    A[0] = m_add_scaled(A[0], c0_f * g0_f, dd)
    A[1] = m_add_scaled(A[1], c0_f * g1_f + c1_f * g0_f, dd)
    A[2] = m_add_scaled(A[2], c1_f * g1_f, dd)

    feats = [
        (mscale(Q(2), sym_outer(wn0, b)), mscale(Q(2), sym_outer(wn1, b))),
        (mscale(Q(2), sym_outer(wn0, v)), mscale(Q(2), sym_outer(wn1, v))),
        (mscale(Q(2), sym_outer(d, b)), None),
        (mscale(Q(2), sym_outer(d, v)), None),
        (outer(b, b), None),
        (mscale(Q(2), sym_outer(b, v)), None),
        (outer(v, v), None),
    ]
    for m, (M0, M1) in enumerate(feats):
        l0_c = coeff_lam[m][0][0] + k_val * coeff_lam[m][1][0]
        l1_c = coeff_lam[m][0][1] + k_val * coeff_lam[m][1][1]
        s0_c = l0_c + l1_c * lam0
        s1_c = l1_c * dlam
        A[0] = m_add_scaled(A[0], s0_c, M0)
        A[1] = m_add_scaled(A[1], s1_c, M0)
        if M1 is not None:
            A[1] = m_add_scaled(A[1], s0_c, M1)
            A[2] = m_add_scaled(A[2], s1_c, M1)

    for m, fv in enumerate([st["fx_cur"], st["fx_nxt"], st["fy"]]):
        l0_c = fval_lam[m][0][0] + k_val * fval_lam[m][1][0]
        l1_c = fval_lam[m][0][1] + k_val * fval_lam[m][1][1]
        F[0] = vadd(F[0], vscale(l0_c + l1_c * lam0, fv))
        F[1] = vadd(F[1], vscale(l1_c * dlam, fv))

    return F, A


def extract_t_coeffs(target_at_t, dim: int, nv: int) -> tuple[dict, dict]:
    """Interpolate target(t) at t = 0, 1, 2 and verify degree <= 2 in t at t = 3."""
    vals = [target_at_t(t) for t in range(4)]
    F_tab = {}
    A_tab = {}
    for b in range(3):
        v0, v1, v2, v3 = [vals[t][0][b] for t in range(4)]
        F_tab[(0, b)] = v0
        F_tab[(1, b)] = [(-3 * x + 4 * y - z) / 2 for x, y, z in zip(v0, v1, v2)]
        F_tab[(2, b)] = [(z - 2 * y + x) / 2 for x, y, z in zip(v0, v1, v2)]
        for r in range(nv):
            require(
                F_tab[(0, b)][r] + 3 * F_tab[(1, b)][r] + 9 * F_tab[(2, b)][r] == v3[r],
                f"Target function vector has degree > 2 in t at s^{b}",
            )

        m0, m1, m2, m3 = [vals[t][1][b] for t in range(4)]
        A_tab[(0, b)] = m0
        A_tab[(1, b)] = [
            [(-3 * m0[i][j] + 4 * m1[i][j] - m2[i][j]) / 2 for j in range(dim)] for i in range(dim)
        ]
        A_tab[(2, b)] = [
            [(m2[i][j] - 2 * m1[i][j] + m0[i][j]) / 2 for j in range(dim)] for i in range(dim)
        ]
        for i in range(dim):
            for j in range(dim):
                require(
                    A_tab[(0, b)][i][j] + 3 * A_tab[(1, b)][i][j] + 9 * A_tab[(2, b)][i][j] == m3[i][j],
                    f"Target quadratic matrix has degree > 2 in t at s^{b}",
                )
    return F_tab, A_tab


def verify_link_fraction(
    name: str,
    deg_t: int,
    dim: int,
    nv: int,
    rows: list,
    F_tab: dict,
    A_tab: dict,
    link: dict,
) -> dict:
    """Verify exact nonnegative multipliers, bivariate polynomial zero residual, and LDL^T PSD."""
    require(link["deg_t"] == deg_t, f"{name}: deg_t mismatch")
    require(link["row_names"] == [r[0] for r in rows], f"{name}: row_names mismatch")
    n_rows = len(rows)
    weights = [Q(w) for w in link["weights"]]
    require(len(weights) == (deg_t + 1) * 2 * n_rows, f"{name}: weight count mismatch")
    require(all(w >= 0 for w in weights), f"{name}: negative multiplier detected")

    mats = {bn: parse_mat(mstr) for bn, mstr in link["matrices"].items()}
    ldlt_info = {bn: pivoted_ldlt_psd(mat, f"{name}:{bn}") for bn, mat in mats.items()}

    Q_slack = {}
    for a in range(deg_t + 1):
        rf0 = F_tab[(a, 0)][:]
        rf1 = F_tab[(a, 1)][:]
        require(all(x == 0 for x in F_tab[(a, 2)]), f"{name}: nonzero s^2 in F_tab at t^{a}")
        q0 = [row[:] for row in A_tab[(a, 0)]]
        q1 = [row[:] for row in A_tab[(a, 1)]]
        q2 = [row[:] for row in A_tab[(a, 2)]]
        for i, (_, r_f, r_A0, r_A1) in enumerate(rows):
            mu0 = weights[(a * 2 + 0) * n_rows + i]
            mu1 = weights[(a * 2 + 1) * n_rows + i]
            dmu = mu1 - mu0
            if mu0 != 0:
                rf0 = vsub(rf0, vscale(mu0, r_f))
                q0 = m_add_scaled(q0, -mu0, r_A0)
                q1 = m_add_scaled(q1, -mu0, r_A1)
            if dmu != 0:
                rf1 = vsub(rf1, vscale(dmu, r_f))
                q1 = m_add_scaled(q1, -dmu, r_A0)
                q2 = m_add_scaled(q2, -dmu, r_A1)
        require(all(x == 0 for x in rf0), f"{name}: s^0 function balance failed at t^{a}")
        require(all(x == 0 for x in rf1), f"{name}: s^1 function balance failed at t^{a}")
        Q_slack[(a, 0)], Q_slack[(a, 1)], Q_slack[(a, 2)] = q0, q1, q2

    if deg_t == 0:
        M0, Ms = mats["M0"], mats["Ms"]
        require(Q_slack[(0, 0)] == blk(M0, dim, 0, 0), f"{name}: Q(0,0) mismatch")
        require(Q_slack[(0, 1)] == madd(sym2(blk(M0, dim, 0, 1)), Ms), f"{name}: Q(0,1) mismatch")
        require(Q_slack[(0, 2)] == msub(blk(M0, dim, 1, 1), Ms), f"{name}: Q(0,2) mismatch")
    else:
        M0, Mt, Ms, Mts = mats["M0"], mats["Mt"], mats["Ms"], mats["Mts"]
        require(Q_slack[(0, 0)] == blk(M0, dim, 0, 0), f"{name}: Q(0,0) mismatch")
        require(Q_slack[(2, 0)] == blk(M0, dim, 1, 1), f"{name}: Q(2,0) mismatch")
        require(Q_slack[(0, 2)] == msub(blk(M0, dim, 2, 2), blk(Ms, dim, 0, 0)), f"{name}: Q(0,2) mismatch")
        require(Q_slack[(2, 2)] == msub(blk(M0, dim, 3, 3), blk(Ms, dim, 1, 1)), f"{name}: Q(2,2) mismatch")
        require(Q_slack[(1, 0)] == madd(sym2(blk(M0, dim, 0, 1)), blk(Mt, dim, 0, 0)), f"{name}: Q(1,0) mismatch")
        require(Q_slack[(0, 1)] == madd(sym2(blk(M0, dim, 0, 2)), blk(Ms, dim, 0, 0)), f"{name}: Q(0,1) mismatch")
        require(Q_slack[(2, 1)] == madd(sym2(blk(M0, dim, 1, 3)), blk(Ms, dim, 1, 1)), f"{name}: Q(2,1) mismatch")
        require(
            Q_slack[(1, 2)]
            == msub(msub(madd(sym2(blk(M0, dim, 2, 3)), blk(Mt, dim, 1, 1)), sym2(blk(Ms, dim, 0, 1))), Mts),
            f"{name}: Q(1,2) mismatch",
        )
        require(
            Q_slack[(1, 1)]
            == madd(
                madd(sym2(madd(blk(M0, dim, 0, 3), blk(M0, dim, 1, 2))), sym2(blk(Mt, dim, 0, 1))),
                madd(sym2(blk(Ms, dim, 0, 1)), Mts),
            ),
            f"{name}: Q(1,1) mismatch",
        )

    return {"ldlt": ldlt_info}


def replay_potential_link(
    rho: Q,
    lo: Q,
    hi: Q,
    base: int,
    kind: str,
    cert: dict,
    gradient_delta: Q = Q(0),
    next_delta: Q = Q(0),
    *,
    include_g_minimum: bool = False,
    potential: tuple | None = None,
    terminal_start: int = 1,
    last_smooth_outputs: int = 1,
    omit_next_smooth_output: bool = False,
) -> dict:
    """Replay an exact rational startup, bridge, descent, or terminal certificate on [lo, hi]."""
    n = {"startup": base, "terminal": 1, "descent": 2, "bridge": 2}[kind]
    dim, nv, rows, states = build_local_model_s(
        n, Q(1) / (4 * rho), lo, hi - lo, include_g_minimum=include_g_minimum
    )
    if omit_next_smooth_output:
        require(kind in ("descent", "bridge"), f"{kind}: omit_next_smooth_output only valid for descent/bridge")
        rows = [
            row for row in rows if not (row[0].startswith("f:") and "Y1" in row[0].split(":")[1:])
        ]

    coeff, shifts = (U_OVERRELAXED_COEFF, FVAL_ZERO) if potential is None else potential

    def energy(j: int, k: int):
        f, m = eval_U_s_at_k(states[j], k, lo, hi - lo, coeff, shifts)
        delta = next_delta if kind == "bridge" and j == 1 else gradient_delta
        if delta != 0:
            grad = vsub(states[j]["b"], states[j]["v"])
            m[0] = m_add_scaled(m[0], delta, outer(grad, grad))
        return f, m

    def target(t: int):
        if kind == "terminal":
            k = terminal_start + t
            f, m = energy(0, k)
            for j, c in enumerate([4 * (1 + (k - 1) * lo), 4 * (k - 1) * (hi - lo)]):
                f[j] = vsub(f[j], vscale(c, states[0]["h"]))
            return f, m
        f, m = energy(0, base + t)
        g, p = energy(1, base + t + 1)
        return {j: vsub(v, g[j]) for j, v in f.items()}, {j: msub(v, p[j]) for j, v in m.items()}

    if kind == "startup":
        f, m = energy(n - 1, n)
        ew = vbasis(dim, 0)
        m[0] = msub(m[0], outer(ew, ew))
        keep = [*range(n + 2), *range(3 * n + 2 - last_smooth_outputs, 3 * n + 2), *range(n + 2, 2 * n + 2)]
        fv = [*range(n + 1), *range(2 * n + 1 - last_smooth_outputs, 2 * n + 1), *range(2 * n + 1, 3 * n + 1)]

        def cut(mat):
            require(
                all(not mat[i][j] for i in range(dim) for j in range(dim) if i not in keep or j not in keep),
                f"startup[{lo},{hi}]@{base}: unexpected support outside reduced coordinates",
            )
            return [[mat[i][j] for j in keep] for i in keep]

        def select(vec):
            require(
                all(not x for i, x in enumerate(vec) if i not in fv),
                f"startup[{lo},{hi}]@{base}: unexpected function support outside reduced coordinates",
            )
            return [vec[j] for j in fv]

        rows = [(s, select(v), cut(b), cut(c)) for s, v, b, c in rows if s in cert["row_names"]]
        F = {(0, j): select(vscale(Q(-1), v)) for j, v in f.items()}
        A = {(0, j): cut(mscale(Q(-1), v)) for j, v in m.items()}
        dim, nv = len(keep), len(fv)
    elif kind == "bridge":
        f, m = target(0)
        F, A = {(0, j): v for j, v in f.items()}, {(0, j): v for j, v in m.items()}
    else:
        F, A = extract_t_coeffs(target, dim, nv)

    label = f"{kind}[{lo},{hi}]@{base}(rho={rho})"
    return verify_link_fraction(label, 0 if kind in ("startup", "bridge") else 2, dim, nv, rows, F, A, cert)


def replay_corrected_start(
    lo: Q,
    hi: Q,
    n: int,
    cert: dict,
    rho: Q,
    gradient_weight: Q,
) -> dict:
    """Replay a scaled or shifted under-relaxed startup R^2 >= V_n or R^2 >= W_n on [lo, hi]."""
    require(n >= 2, f"corrected-{n}: requires n >= 2")
    dim, nv, rows, states = build_local_model_s(n, Q(1) / (4 * rho), lo, hi - lo)
    st = states[-1]
    w0, w1 = states[-2]["wn"]
    d = st["d"]
    t, dt = (n - 1) * lo, (n - 1) * (hi - lo)
    h = vadd(vsub(vscale(Q(2), st["h"]), st["fy"]), st["fx_cur"])
    f = {j: vscale(c, h) for j, c in enumerate([t, dt, Q(0)])}
    m = {0: outer(w0, w0), 1: mscale(Q(2), sym_outer(w0, w1)), 2: outer(w1, w1)}
    for j, c in enumerate([t * (t + 2), 2 * (t + 1) * dt, dt * dt]):
        m[j] = m_add_scaled(m[j], c, outer(d, d))
    grad = vsub(st["b"], st["v"])
    for j, c in enumerate([t, dt]):
        m[j] = m_add_scaled(m[j], -gradient_weight * c, outer(grad, grad))

    F = {(0, j): vscale(Q(-1), f[j]) for j in f}
    A = {(0, j): mscale(Q(-1), m[j]) for j in m}
    ew = vbasis(dim, 0)
    A[(0, 0)] = madd(A[(0, 0)], outer(ew, ew))

    ix = [0, *range(1, n + 1), *range(n + 2, 2 * n + 2)]
    fv = [*range(n), *range(2 * n + 1, 3 * n + 1)]

    def cut(mat):
        require(
            all(not mat[i][j] for i in range(dim) for j in range(dim) if i not in ix or j not in ix),
            f"corrected-{n}[{lo},{hi}]: unexpected quadratic support",
        )
        return [[mat[i][j] for j in ix] for i in ix]

    def select(vec):
        require(
            all(not x for i, x in enumerate(vec) if i not in fv),
            f"corrected-{n}[{lo},{hi}]: unexpected function support",
        )
        return [vec[j] for j in fv]

    rows = [(s, select(v), cut(b), cut(c)) for s, v, b, c in rows if s in cert["row_names"]]
    F = {k: select(v) for k, v in F.items()}
    A = {k: cut(v) for k, v in A.items()}
    label = f"corrected-{n}[{lo},{hi}](rho={rho})"
    return verify_link_fraction(label, cert["deg_t"], len(ix), len(fv), rows, F, A, cert)
