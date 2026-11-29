"""Minimal self-contained skeptical micro-kernel verifying every rational LDL^T matrix certificate.

Imports ONLY Python standard library modules (`fractions`, `hashlib`, `json`, `math`, `pathlib`, `sys`).
Does NOT import anything from `verifier/` or any third-party package.
"""
from __future__ import annotations

from fractions import Fraction as Q
from math import comb
from pathlib import Path
import hashlib
import json
import sys
import time

if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 20000:
    sys.set_int_max_str_digits(20000)

CERT_DIR = Path(__file__).resolve().parent / "certificates"
HALF = Q(1, 2)
STATS = {"certs": 0, "matrices": 0, "pivots": 0}


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def ldlt(A: list[list[Q]], tag: str) -> int:
    n = len(A)
    for i in range(n):
        req(len(A[i]) == n, f"{tag}: non-square")
        for j in range(i + 1, n):
            req(A[i][j] == A[j][i], f"{tag}: asymmetric ({i},{j})")
    W = [r[:] for r in A]
    perm, L, D = list(range(n)), [[Q(i == j) for j in range(n)] for i in range(n)], [Q(0)] * n
    for k in range(n):
        p = max(range(k, n), key=lambda i: W[i][i])
        req(W[p][p] >= 0, f"{tag}: negative pivot {W[p][p]} at {k}")
        if p != k:
            perm[k], perm[p] = perm[p], perm[k]
            W[k], W[p] = W[p], W[k]
            for row in W:
                row[k], row[p] = row[p], row[k]
            for j in range(k):
                L[k][j], L[p][j] = L[p][j], L[k][j]
        piv = W[k][k]
        if piv == 0:
            req(all(W[i][j] == 0 for i in range(k, n) for j in range(k, n)), f"{tag}: nonzero under 0 pivot")
            break
        D[k] = piv
        for i in range(k + 1, n):
            L[i][k] = W[i][k] / piv
        for i in range(k + 1, n):
            lik = L[i][k]
            if lik:
                for j in range(i, n):
                    if L[j][k]:
                        W[i][j] -= lik * L[j][k] * piv
                        W[j][i] = W[i][j]
    for i in range(n):
        for j in range(i, n):
            rhs = sum((L[i][m] * D[m] * L[j][m] for m in range(i + 1)), Q(0))
            req(A[perm[i]][perm[j]] == rhs, f"{tag}: LDLT mismatch ({i},{j})")
    STATS["matrices"] += 1
    STATS["pivots"] += n
    return sum(d > 0 for d in D)


# --- Exact univariate Q[x] polynomials (ascending) ---
def pt(p: list[Q]) -> list[Q]:
    o = [Q(c) for c in p]
    while o and o[-1] == 0:
        o.pop()
    return o


def pa(a: list[Q], b: list[Q], s: int = 1) -> list[Q]:
    o = [Q(0)] * max(len(a), len(b))
    for i, c in enumerate(a):
        o[i] += c
    for i, c in enumerate(b):
        o[i] += s * c
    return pt(o)


def pm(a: list[Q], b: list[Q]) -> list[Q]:
    a, b = pt(a), pt(b)
    if not a or not b:
        return []
    o = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            o[i + j] += x * y
    return pt(o)


def pdm(a: list[Q], b: list[Q]) -> tuple[list[Q], list[Q]]:
    r, b = pt(a), pt(b)
    req(bool(b), "poly div0")
    db, lc = len(b) - 1, b[-1]
    q = [Q(0)] * max(0, len(r) - db)
    while r and len(r) - 1 >= db:
        sh, fac = len(r) - 1 - db, r[-1] / lc
        q[sh] = fac
        for j, cb in enumerate(b):
            r[sh + j] -= fac * cb
        r = pt(r)
    return pt(q), r


def pgcd(a: list[Q], b: list[Q]) -> list[Q]:
    norm = lambda p: [c / p[-1] for c in p] if p else []
    a, b = norm(pt(a)), norm(pt(b))
    while b:
        _, r = pdm(a, b)
        a, b = b, norm(r)
    return a


def plcm(ps: list[list[Q]]) -> list[Q]:
    acc = [Q(1)]
    for p in ps:
        q, _ = pdm(p, pgcd(acc, p))
        acc = pm(acc, q)
    return [c / acc[-1] for c in acc]


def paff(p: list[Q], lo: Q, dl: Q) -> list[Q]:
    acc: list[Q] = []
    for c in reversed(p):
        acc = pa(pm(acc, pt([lo, dl])), [c] if c else [])
    return acc


def pbern(p_s: list[Q], deg: int | None = None) -> list[Q]:
    t = pt(p_s)
    d = max(0, len(t) - 1) if deg is None else deg
    a = t + [Q(0)] * (d + 1 - len(t))
    return [sum((a[k] * Q(comb(j, k), comb(d, k)) for k in range(j + 1)), Q(0)) for j in range(d + 1)]


# --- Fixed-horizon rational Bernstein -> LDL^T check ---
def check_fixed(name: str, cert: dict, lo: Q, hi: Q, rho: Q) -> None:
    n, dl = int(name[1:]), hi - lo
    ws = [(pt([Q(c) for c in reversed(num)]), pt([Q(c) for c in reversed(den)])) for num, den in cert["rational_weights"]]
    com = plcm([d for _, d in ws])
    if sum(c * lo**i for i, c in enumerate(com)) < 0:
        com = [-c for c in com]
    com_s = paff(com, lo, dl)
    req(min(pbern(com_s)) > 0, f"{name}: bad common denom")
    w_s = []
    for row, (np, dp) in zip(cert["row_names"], ws, strict=True):
        q, r = pdm(com, dp)
        req(not r, f"{name}: bad div")
        wc = paff(pm(np, q), lo, dl)
        req(min(pbern(wc)) >= 0, f"{name}: negative bernstein {row}")
        w_s.append(wc)

    dim, nv = 2 * n + 2, 2 * n + 1
    e = lambda m, i: [Q(int(j == i)) for j in range(m)]
    zv, zf = [Q(0)] * dim, [Q(0)] * nv
    w0, w1 = e(dim, 0), zv[:]
    fp, gp = [(zv, zv, zv, zf)], [(zv, zv, zv, zf)]
    y0, y1 = zv[:], zv[:]
    for i in range(n):
        a, b = e(dim, 1 + i), e(dim, 1 + n + i)
        x0, x1 = [w0[r] - HALF * a[r] for r in range(dim)], w1[:]
        y0, y1 = [2 * x0[r] - w0[r] - HALF * b[r] for r in range(dim)], [2 * x1[r] - w1[r] for r in range(dim)]
        d0 = [y0[r] - x0[r] for r in range(dim)]
        req(all(y1[r] == x1[r] for r in range(dim)), f"{name}: non-const y-x")
        w0 = [w0[r] + lo * d0[r] for r in range(dim)]
        w1 = [w1[r] + dl * d0[r] for r in range(dim)]
        fp.append((x0, x1, a, e(nv, i)))
        gp.append((y0, y1, b, e(nv, n + i)))
    fp.append((y0, y1, e(dim, dim - 1), e(nv, nv - 1)))

    f_poly = [[Q(0)] * 0 for _ in range(nv)]
    tf = pm([Q(-2 * (1 + (n - 1) * lo)), Q(-2 * (n - 1) * dl)] if n > 1 else [Q(-2)], com_s)
    for r in range(nv):
        c = fp[-1][3][r] + gp[-1][3][r]
        if c:
            f_poly[r] = [c * x for x in tf]
    m_poly = [[[] for _ in range(dim)] for _ in range(dim)]
    m_poly[0][0] = com_s[:]

    for row, ws_i in zip(cert["row_names"], w_s, strict=True):
        if not ws_i:
            continue
        typ, is_, js_ = row.split(":")
        xi0, xi1, ai, fi = {"f": fp, "g": gp}[typ][int(is_)]
        xj0, xj1, aj, fj = {"f": fp, "g": gp}[typ][int(js_)]
        for r in range(nv):
            if fi[r] != fj[r]:
                f_poly[r] = pa(f_poly[r], [-(fi[r] - fj[r]) * c for c in ws_i])
        dx0 = [xi0[r] - xj0[r] for r in range(dim)]
        dx1 = [xi1[r] - xj1[r] for r in range(dim)]
        for r in range(dim):
            for c in range(dim):
                v0 = (aj[r] * dx0[c] + aj[c] * dx0[r]) / 2 + ((ai[r] - aj[r]) * (ai[c] - aj[c]) / (4 * rho) if typ == "f" else 0)
                if v0:
                    m_poly[r][c] = pa(m_poly[r][c], [v0 * x for x in ws_i])
                v1 = (aj[r] * dx1[c] + aj[c] * dx1[r]) / 2
                if v1:
                    m_poly[r][c] = pa(m_poly[r][c], pm([Q(0), v1], ws_i))

    req(all(not fp_ for fp_ in f_poly), f"{name}: f_poly != 0")
    keep = [i for i in range(dim) if i != n + 1]
    rd = len(keep)
    mr = [[m_poly[i][j] for j in keep] for i in keep]
    d = max(0, *(len(mr[r][c]) - 1 for r in range(rd) for c in range(rd) if mr[r][c]))
    for j in range(d + 1):
        mat = [[sum((mr[r][c][k] * Q(comb(j, k), comb(d, k)) for k in range(min(j + 1, len(mr[r][c])))), Q(0)) for c in range(rd)] for r in range(rd)]
        ldlt(mat, f"{name}[{lo},{hi}]:B{j}")
    STATS["certs"] += 1


# --- Local potential Positivstellensatz -> LDL^T check ---
U_OVER = [
    [[Q(-1, 2), Q(0)], [Q(0), Q(0)]], [[Q(-1, 8), Q(0)], [Q(0), Q(0)]], [[Q(7, 8), Q(0)], [Q(0), Q(1, 2)]],
    [[Q(-23, 8), Q(0)], [Q(3, 2), Q(0)]], [[Q(2), Q(0)], [Q(-3, 8), Q(0)]], [[Q(-15, 8), Q(0)], [Q(3, 8), Q(0)]],
    [[Q(17, 4), Q(0)], [Q(0), Q(0)]],
]
FVAL_SHARED = [[[Q(0), Q(0)], [Q(-1, 2), Q(1)]], [[Q(0), Q(0)], [Q(1, 2), Q(0)]], [[Q(0), Q(0)], [Q(0), Q(-1)]]]
FVAL_ZERO = [[[Q(0), Q(0)], [Q(0), Q(0)]] for _ in range(3)]


def check_link(rho: Q, lo: Q, hi: Q, base: int, kind: str, cert: dict, dg: Q = Q(0), ng: Q = Q(0), *,
               ig: bool = False, coeff=None, fval=FVAL_ZERO, t0: int = 1, ret: int = 1, omit_y1: bool = False,
               corrected_gw: Q | None = None) -> None:
    n = base if kind in ("startup", "corrected") else {"terminal": 1, "descent": 2, "bridge": 2}[kind]
    dim, nv, sq = 3 * n + 2, 3 * n + 1, Q(1) / (4 * rho)
    eb = lambda m, i: [Q(int(j == i)) for j in range(m)]
    va = lambda a, b, s=1: [x + s * y for x, y in zip(a, b, strict=True)]
    vs = lambda c, a: [c * x for x in a]
    out = lambda u, v: [[x * y for y in v] for x in u]
    sym = lambda u, v: [[(u[i] * v[j] + u[j] * v[i]) / 2 for j in range(len(u))] for i in range(len(u))]
    ma = lambda A, c, B: A if c == 0 else [[A[i][j] + c * B[i][j] for j in range(len(A))] for i in range(len(A))]
    blk = lambda M, d, p, q: [[M[p * d + i][q * d + j] for j in range(d)] for i in range(d)]
    s2 = lambda X: [[X[i][j] + X[j][i] for j in range(len(X))] for i in range(len(X))]

    aa = [eb(dim, 1 + i) for i in range(n + 1)]
    xi = [eb(dim, 2 + n + i) for i in range(n)]
    cc = [eb(dim, 2 + 2 * n + i) for i in range(n)]
    fx, fy, gy = [eb(nv, i) for i in range(n + 1)], [eb(nv, n + 1 + i) for i in range(n)], [eb(nv, 2 * n + 1 + i) for i in range(n)]
    fp, gp = {"s": ([Q(0)] * dim, [Q(0)] * dim, [Q(0)] * dim, [Q(0)] * nv)}, {"s": ([Q(0)] * dim, [Q(0)] * dim, [Q(0)] * dim, [Q(0)] * nv)}
    st0, st1, sts = eb(dim, 0), [Q(0)] * dim, []
    for i in range(n):
        x0 = va(st0, vs(HALF, aa[i]), -1)
        y0 = va(va(vs(Q(2), x0), st0, -1), vs(HALF, xi[i]), -1)
        d = va(x0, y0, -1)
        wn0, wn1 = va(st0, vs(lo, d), -1), va(st1, vs(hi - lo, d), -1)
        fp[f"X{i}"], fp[f"Y{i}"], gp[f"Y{i}"] = (x0, st1[:], aa[i], fx[i]), (y0, st1[:], cc[i], fy[i]), (y0, st1[:], xi[i], gy[i])
        sts.append({"wn": (wn0, wn1), "d": d, "b": vs(HALF, aa[i + 1]), "v": vs(HALF, va(aa[i + 1], aa[i], -1)),
                    "h": vs(HALF, va(fy[i], gy[i])), "fx": fx[i], "fxn": fx[i + 1], "fy": fy[i]})
        st0, st1 = wn0, wn1
    fp[f"X{n}"] = (va(st0, vs(HALF, aa[n]), -1), st1[:], aa[n], fx[n])

    rows = []
    for knd, pts in (("f", fp), ("g", gp)):
        for ln, (xl0, xl1, gl, fl) in pts.items():
            for rn, (xr0, xr1, gr, fr) in pts.items():
                if ln == rn or (knd == "g" and rn == "s" and not ig):
                    continue
                if omit_y1 and knd == "f" and "Y1" in (ln, rn):
                    continue
                A0 = ma([[Q(0)] * dim for _ in range(dim)], Q(-1), sym(gr, va(xl0, xr0, -1)))
                if knd == "f":
                    dgv = va(gl, gr, -1)
                    A0 = ma(A0, -sq, out(dgv, dgv))
                A1 = ma([[Q(0)] * dim for _ in range(dim)], Q(-1), sym(gr, va(xl1, xr1, -1)))
                rows.append((f"{knd}:{ln}:{rn}", va(fl, fr, -1), A0, A1))

    cf = U_OVER if coeff is None else coeff
    def eval_u(st, kv):
        wn0, wn1 = st["wn"]
        d, b, v = st["d"], st["b"], st["v"]
        F = {0: [Q(0)] * nv, 1: [Q(0)] * nv, 2: [Q(0)] * nv}
        A = {0: out(wn0, wn0), 1: [[2 * x for x in r] for r in sym(wn0, wn1)], 2: out(wn1, wn1)}
        F[0], F[1] = va(F[0], vs(2 * kv * lo, st["h"])), va(F[1], vs(2 * kv * (hi - lo), st["h"]))
        dd = out(d, d)
        c0, c1, g0, g1 = kv * lo, kv * (hi - lo), kv * lo + 2 - 2 * lo, (kv - 2) * (hi - lo)
        A[0], A[1], A[2] = ma(A[0], c0 * g0, dd), ma(A[1], c0 * g1 + c1 * g0, dd), ma(A[2], c1 * g1, dd)
        feats = [(ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(wn0, b)), ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(wn1, b))),
                 (ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(wn0, v)), ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(wn1, v))),
                 (ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(d, b)), None),
                 (ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(d, v)), None),
                 (out(b, b), None), (ma([[Q(0)] * dim for _ in range(dim)], Q(2), sym(b, v)), None), (out(v, v), None)]
        for m_i, (M0, M1) in enumerate(feats):
            l0 = cf[m_i][0][0] + kv * cf[m_i][1][0]
            l1 = cf[m_i][0][1] + kv * cf[m_i][1][1]
            s0, s1 = l0 + l1 * lo, l1 * (hi - lo)
            A[0], A[1] = ma(A[0], s0, M0), ma(A[1], s1, M0)
            if M1 is not None:
                A[1], A[2] = ma(A[1], s0, M1), ma(A[2], s1, M1)
        for m_i, fv in enumerate((st["fx"], st["fxn"], st["fy"])):
            l0, l1 = fval[m_i][0][0] + kv * fval[m_i][1][0], fval[m_i][0][1] + kv * fval[m_i][1][1]
            F[0], F[1] = va(F[0], vs(l0 + l1 * lo, fv)), va(F[1], vs(l1 * (hi - lo), fv))
        return F, A

    def tgt(t_v):
        if kind == "corrected":
            st, (w0, w1) = sts[-1], sts[-2]["wn"]
            t_c, dt_c = (n - 1) * lo, (n - 1) * (hi - lo)
            hv = va(va(vs(Q(2), st["h"]), st["fy"], -1), st["fx"])
            f = {0: vs(t_c, hv), 1: vs(dt_c, hv), 2: [Q(0)] * nv}
            m = {0: out(w0, w0), 1: [[2 * x for x in r] for r in sym(w0, w1)], 2: out(w1, w1)}
            dd = out(st["d"], st["d"])
            for j, c in enumerate((t_c * (t_c + 2), 2 * (t_c + 1) * dt_c, dt_c * dt_c)):
                m[j] = ma(m[j], c, dd)
            gv = va(st["b"], st["v"], -1)
            for j, c in enumerate((t_c, dt_c)):
                m[j] = ma(m[j], -corrected_gw * c, out(gv, gv))
            return f, m
        if kind == "terminal":
            kv = t0 + t_v
            f, m = eval_u(sts[0], kv)
            if dg:
                gv = va(sts[0]["b"], sts[0]["v"], -1)
                m[0] = ma(m[0], dg, out(gv, gv))
            for j, c in enumerate((4 * (1 + (kv - 1) * lo), 4 * (kv - 1) * (hi - lo))):
                f[j] = va(f[j], vs(c, sts[0]["h"]), -1)
            return f, m
        f, m = eval_u(sts[0] if kind != "startup" else sts[-1], base + t_v)
        if dg:
            gv = va((sts[0] if kind != "startup" else sts[-1])["b"], (sts[0] if kind != "startup" else sts[-1])["v"], -1)
            m[0] = ma(m[0], dg, out(gv, gv))
        if kind == "startup":
            return f, m
        g, p = eval_u(sts[1], base + t_v + 1)
        del_n = ng if kind == "bridge" else dg
        if del_n:
            gv = va(sts[1]["b"], sts[1]["v"], -1)
            p[0] = ma(p[0], del_n, out(gv, gv))
        return {j: va(v, g[j], -1) for j, v in f.items()}, {j: ma(v, Q(-1), p[j]) for j, v in m.items()}

    if kind in ("startup", "corrected"):
        f, m = tgt(0)
        ew = eb(dim, 0)
        m[0] = ma(m[0], Q(-1), out(ew, ew))
        ix = ([0, *range(1, n + 1), *range(n + 2, 2 * n + 2)] if kind == "corrected"
              else [*range(n + 2), *range(3 * n + 2 - ret, 3 * n + 2), *range(n + 2, 2 * n + 2)])
        fv = ([*range(n), *range(2 * n + 1, 3 * n + 1)] if kind == "corrected"
              else [*range(n + 1), *range(2 * n + 1 - ret, 2 * n + 1), *range(2 * n + 1, 3 * n + 1)])
        rows = [(s, [v[j] for j in fv], [[b[r][c] for c in ix] for r in ix], [[c[r][j2] for j2 in ix] for r in ix])
                for s, v, b, c in rows if s in cert["row_names"]]
        F = {(0, j): [Q(-1) * v[i] for i in fv] for j, v in f.items()}
        A = {(0, j): [[Q(-1) * m[j][r][c] for c in ix] for r in ix] for j in m}
        dim, nv = len(ix), len(fv)
    elif kind == "bridge":
        f, m = tgt(0)
        F, A = {(0, j): v for j, v in f.items()}, {(0, j): v for j, v in m.items()}
    else:
        vs_t = [tgt(t) for t in range(4)]
        F, A = {}, {}
        for b in range(3):
            v0, v1, v2, v3 = [vs_t[t][0][b] for t in range(4)]
            F[(0, b)], F[(1, b)], F[(2, b)] = v0, [(-3 * x + 4 * y - z) / 2 for x, y, z in zip(v0, v1, v2)], [(z - 2 * y + x) / 2 for x, y, z in zip(v0, v1, v2)]
            m0, m1, m2, m3 = [vs_t[t][1][b] for t in range(4)]
            A[(0, b)] = m0
            A[(1, b)] = [[(-3 * m0[i][j] + 4 * m1[i][j] - m2[i][j]) / 2 for j in range(dim)] for i in range(dim)]
            A[(2, b)] = [[(m2[i][j] - 2 * m1[i][j] + m0[i][j]) / 2 for j in range(dim)] for i in range(dim)]
            req(all(F[(0, b)][r] + 3 * F[(1, b)][r] + 9 * F[(2, b)][r] == v3[r] for r in range(nv)), f"{kind}: deg_t>2")
            req(all(A[(0, b)][i][j] + 3 * A[(1, b)][i][j] + 9 * A[(2, b)][i][j] == m3[i][j] for i in range(dim) for j in range(dim)), f"{kind}: deg_t>2")

    deg_t = cert["deg_t"]
    ws = [Q(w) for w in cert["weights"]]
    req(cert["row_names"] == [r[0] for r in rows] and all(w >= 0 for w in ws), f"{kind}: bad weights")
    mats = {bn: [[Q(x) for x in r] for r in m] for bn, m in cert["matrices"].items()}
    for bn, mat in mats.items():
        ldlt(mat, f"{kind}[{lo},{hi}]@{base}:{bn}")

    Qs = {}
    n_rows = len(rows)
    for a in range(deg_t + 1):
        rf0, rf1 = F[(a, 0)][:], F[(a, 1)][:]
        q0, q1, q2 = [r[:] for r in A[(a, 0)]], [r[:] for r in A[(a, 1)]], [r[:] for r in A[(a, 2)]]
        for i, (_, rf, rA0, rA1) in enumerate(rows):
            mu0, mu1 = ws[(a * 2) * n_rows + i], ws[(a * 2 + 1) * n_rows + i]
            if mu0:
                rf0, q0, q1 = va(rf0, vs(mu0, rf), -1), ma(q0, -mu0, rA0), ma(q1, -mu0, rA1)
            if mu1 != mu0:
                dmu = mu1 - mu0
                rf1, q1, q2 = va(rf1, vs(dmu, rf), -1), ma(q1, -dmu, rA0), ma(q2, -dmu, rA1)
        req(all(x == 0 for x in rf0 + rf1), f"{kind}: f balance")
        Qs[(a, 0)], Qs[(a, 1)], Qs[(a, 2)] = q0, q1, q2
    if deg_t == 0:
        M0, Ms = mats["M0"], mats["Ms"]
        req(Qs[(0, 0)] == blk(M0, dim, 0, 0) and Qs[(0, 1)] == ma(s2(blk(M0, dim, 0, 1)), Q(1), Ms) and Qs[(0, 2)] == ma(blk(M0, dim, 1, 1), Q(-1), Ms), f"{kind}: M mismatch")
    else:
        M0, Mt, Ms, Mts = mats["M0"], mats["Mt"], mats["Ms"], mats["Mts"]
        req(Qs[(0, 0)] == blk(M0, dim, 0, 0) and Qs[(2, 0)] == blk(M0, dim, 1, 1), f"{kind}: M mismatch")
        req(Qs[(0, 2)] == ma(blk(M0, dim, 2, 2), Q(-1), blk(Ms, dim, 0, 0)) and Qs[(2, 2)] == ma(blk(M0, dim, 3, 3), Q(-1), blk(Ms, dim, 1, 1)), f"{kind}: M mismatch")
        req(Qs[(1, 0)] == ma(s2(blk(M0, dim, 0, 1)), Q(1), blk(Mt, dim, 0, 0)) and Qs[(0, 1)] == ma(s2(blk(M0, dim, 0, 2)), Q(1), blk(Ms, dim, 0, 0)), f"{kind}: M mismatch")
        req(Qs[(2, 1)] == ma(s2(blk(M0, dim, 1, 3)), Q(1), blk(Ms, dim, 1, 1)), f"{kind}: M mismatch")
        req(Qs[(1, 2)] == ma(ma(ma(s2(blk(M0, dim, 2, 3)), Q(1), blk(Mt, dim, 1, 1)), Q(-1), s2(blk(Ms, dim, 0, 1))), Q(-1), Mts), f"{kind}: M mismatch")
        req(Qs[(1, 1)] == ma(ma(s2(ma(blk(M0, dim, 0, 3), Q(1), blk(M0, dim, 1, 2))), Q(1), s2(blk(Mt, dim, 0, 1))), Q(1), ma(s2(blk(Ms, dim, 0, 1)), Q(1), Mts)), f"{kind}: M mismatch")
    STATS["certs"] += 1


def replay_all() -> None:
    t0 = time.perf_counter()
    load = lambda fn: json.loads((CERT_DIR / fn).read_bytes().decode("utf-8"))
    print("=== Standalone Micro-Kernel Replay (Zero External Libraries) ===")

    # 1. Certificate bundles 01..08
    c1 = load("01_interval_1_3_to_2_3.json")
    for ls, hs, knd, ns in [("1/3", "1/2", "direct", range(2, 8)), ("1/2", "2/3", "direct", range(2, 6)),
                            ("1/2", "2/3", "scaled", [6, 7]), ("1/3", "2/3", "scaled", [8, 9, 10])]:
        for n in ns:
            key = f"{knd},11/6,{ls},{hs},{n}"
            check_fixed(f"N{n}", c1[key], Q(ls), Q(hs), Q(11, 6)) if knd == "direct" else check_link(Q(11, 6), Q(ls), Q(hs), n, "corrected", c1[key], corrected_gw=Q(6, 11))

    c2 = load("02_interval_2_3_to_7_9.json")
    for n in range(2, 6):
        check_fixed(f"N{n}", c2[f"direct,11/6,2/3,7/9,{n}"], Q(2, 3), Q(7, 9), Q(11, 6))
    check_link(Q(11, 6), Q(2, 3), Q(7, 9), 6, "corrected", c2["shifted,11/6,2/3,7/9,6"], corrected_gw=Q(24, 55))

    c3, c4 = load("03_interval_7_9_to_1_prefix.json"), load("04_interval_7_9_to_1_tail.json")
    for n in range(2, 10):
        ends = [Q(7, 9), Q(8, 9), Q(1)] if n < 9 else [Q(7, 9), Q(5, 6), Q(8, 9), Q(17, 18), Q(1)]
        for lo, hi, cert in zip(ends[:-1], ends[1:], c3[f"N{n}"], strict=True):
            check_fixed(f"N{n}", cert, lo, hi, Q(373, 204))
    for cell in c4["cells"]:
        lo, hi, tail = Q(cell["lo"]), Q(cell["hi"]), cell["tail"]
        cf = [[[Q(x) for x in pair] for pair in feat] for feat in cell["coefficients"]]
        d = Q(cell["startup"]["delta"])
        check_link(Q(373, 204), lo, hi, 10, "startup", cell["startup"]["cert"], d, ig=cell["startup"]["include_g_minimum"], coeff=cf, fval=FVAL_SHARED, ret=cell["startup"]["retained"])
        for k in range(10, tail):
            st = cell["bridges"][str(k)]
            nd = Q(st["next_delta"])
            check_link(Q(373, 204), lo, hi, k, "bridge", st["cert"], d, nd, coeff=cf, fval=FVAL_SHARED, omit_y1=True)
            d = nd
        check_link(Q(373, 204), lo, hi, tail, "descent", cell["descent"], coeff=cf, fval=FVAL_SHARED, omit_y1=True)
        check_link(Q(373, 204), lo, hi, 10, "terminal", cell["terminal"], coeff=cf, fval=FVAL_SHARED, t0=10)

    c5 = load("05_interval_1_to_6_5.json")
    for n in range(2, 6):
        check_fixed(f"N{n}", c5[f"direct-{n}"], Q(1), Q(6, 5), Q(11, 6))
    for knd, n in (("startup", 6), ("descent", 6), ("terminal", 1)):
        check_link(Q(11, 6), Q(1), Q(6, 5), n, knd, c5[f"{knd}-{n}"])

    c6 = load("06_interval_6_5_to_7_5.json")
    for ls, hs, knd, ns in [("6/5", "7/5", "direct", range(2, 6)), ("6/5", "7/5", "startup", [6]), ("13/10", "7/5", "startup", [7]),
                            ("27/20", "7/5", "startup", [8]), ("6/5", "13/10", "descent", [6]), ("13/10", "27/20", "descent", [7]),
                            ("6/5", "7/5", "descent", [8]), ("6/5", "7/5", "terminal", [1])]:
        for n in ns:
            cert = c6[f"{knd},11/6,{ls},{hs},{n}"]
            check_fixed(f"N{n}", cert, Q(ls), Q(hs), Q(11, 6)) if knd == "direct" else check_link(Q(11, 6), Q(ls), Q(hs), n, knd, cert)

    c7, c8 = load("07_interval_7_5_to_phi_base.json"), load("08_interval_7_5_to_phi_split.json")
    check_fixed("N2", c7["N2"], Q(7, 5), Q(37, 25), Q(373, 204))
    for n in (3, 4, 5):
        check_fixed(f"N{n}", c7[f"N{n}"], Q(7, 5), Q(81, 50), Q(373, 204))
    for n in (6, 7):
        for (l, r), cert in zip([(Q(7, 5), Q(3, 2)), (Q(3, 2), Q(81, 50))], c7[f"N{n}"], strict=True):
            check_fixed(f"N{n}", cert, l, r, Q(373, 204))
    check_link(Q(373, 204), Q(7, 5), Q(81, 50), 1, "terminal", c7["terminal"])
    check_link(Q(373, 204), Q(7, 5), Q(81, 50), 64, "descent", c7["descent"])
    for k in range(63, 44, -1):
        check_link(Q(373, 204), Q(7, 5), Q(81, 50), k, "bridge", c7["bridge"][str(k)]["cert"])
    for n, ends in [(8, [Q(7, 5), Q(3, 2), Q(81, 50)]), (9, [Q(7, 5), Q(3, 2), Q(39, 25), Q(81, 50)])]:
        for l, r, cert in zip(ends[:-1], ends[1:], c8[f"N{n}"], strict=True):
            check_fixed(f"N{n}", cert, l, r, Q(373, 204))
    for cell in c8["cells"]:
        lo, hi, d = Q(cell["lo"]), Q(cell["hi"]), Q(0)
        for k in range(44, 9, -1):
            st = cell["links"][str(k)]
            req(Q(st["next_delta"]) == d, f"[{lo},{hi}] k={k} delta chain")
            cur = Q(st["delta"])
            check_link(Q(373, 204), lo, hi, k, "bridge", st["cert"], cur, d, ig=True)
            d = cur
        check_link(Q(373, 204), lo, hi, 10, "startup", cell["startup"]["cert"], d, ig=True, ret=1)

    # 2. Star-startup 33 quadratic Bernstein intervals (pure LDL^T)
    def star_mat(n: int, lam: Q) -> list[list[Q]]:
        k, dim, rho = n - 1, 2 * n, Q(64, 35)
        M = [[Q(0) for _ in range(dim)] for _ in range(dim)]
        for i in range(n):
            M[i][i] = (Q(1) if i < k else Q(k - 1)) / rho
            M[n + i][n + i] = 2 - lam if i < k else -k * (2 + k * lam)
        def sa(l, r):
            for h, a in l.items():
                for j, b in r.items():
                    M[h][j] += a * b / 2
                    M[j][h] += a * b / 2
        for i in range(k):
            p = {n + j: lam for j in range(i, k)}
            p.update({i: Q(-1), k: Q(1)})
            yd = dict(p)
            yd[n + i] -= 1
            yd[n + k] = Q(1)
            bf, bg = Q(2 * i, k - i), Q(2 * i, k - i) + Q(2) / ((k - i) * lam)
            sa({k: 2 + bf, i: -bf}, p)
            sa({n + k: 2 + bg, k: -(2 + bg), n + i: -bg, i: bg}, yd)
            sa({i: (1 + bf) / rho, k: -(1 + bf) / rho}, {i: Q(1), k: Q(-1)})
        return [[lam * x for x in row[:-1]] for row in M[:-1]]

    for n in range(9, 43):
        lo_n, hi_n = Q(3, n), min(Q(1, 3), Q(3, n - 1))
        L = star_mat(n, lo_n)
        req(ldlt(L, f"star@{n}:L") == len(L), f"star@{n}:L rank")
        if lo_n < hi_n:
            R, M = star_mat(n, hi_n), star_mat(n, (lo_n + hi_n) / 2)
            C = [[2 * m - (a + b) / 2 for a, b, m in zip(lr, rr, mr)] for lr, rr, mr in zip(L, R, M)]
            req(ldlt(C, f"star@{n}:C") == len(C) and ldlt(R, f"star@{n}:R") == len(R), f"star@{n} rank")
        STATS["certs"] += 1

    dt = time.perf_counter() - t0
    print(f"Verified {STATS['certs']} certificates, {STATS['matrices']} PSD matrices, {STATS['pivots']} exact pivots via pure LDL^T in {dt:.2f}s.")


if __name__ == "__main__":
    replay_all()
