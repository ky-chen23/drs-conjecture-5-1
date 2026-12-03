"""Independent standard-library replay of the 15 v3 matrix certificates."""
from __future__ import annotations

from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sys
import time

if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 20000:
    sys.set_int_max_str_digits(20000)

CERT_DIR = Path(__file__).resolve().parent / "certificates"
HALF = Q(1, 2)
STATS = {"certs": 0, "matrices": 0}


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
def check_fixed(name: str, cert: dict, lo: Q, hi: Q, rho: Q, *, eliminate_initial_point: bool = False) -> None:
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
    # The tight orbit gives a kernel vector (A_n, 0^n, 1^n, 0).
    a_n = [1 + (n - 1) * lo, (n - 1) * dl]
    for row in m_poly:
        residual = pm(row[0], a_n)
        for entry in row[n + 1:2 * n + 1]:
            residual = pa(residual, entry)
        req(not residual, f"{name}: equality kernel failed")
    if eliminate_initial_point:
        req(min(a_n[0], sum(a_n)) > 0, f"{name}: vanishing initial coordinate")
    omitted = 0 if eliminate_initial_point else n + 1
    keep = [i for i in range(dim) if i != omitted]
    rd = len(keep)
    mr = [[m_poly[i][j] for j in keep] for i in keep]
    d = max(0, *(len(mr[r][c]) - 1 for r in range(rd) for c in range(rd) if mr[r][c]))
    for j in range(d + 1):
        mat = [[sum((mr[r][c][k] * Q(comb(j, k), comb(d, k)) for k in range(min(j + 1, len(mr[r][c])))), Q(0)) for c in range(rd)] for r in range(rd)]
        ldlt(mat, f"{name}[{lo},{hi}]:B{j}")
    STATS["certs"] += 1


# --- Local potential Positivstellensatz -> LDL^T check ---
FVAL_ZERO = [[[Q(0), Q(0)], [Q(0), Q(0)]] for _ in range(3)]


def check_link(rho: Q, lo: Q, hi: Q, base: int, kind: str, cert: dict, *,
               coeff, ig: bool = True, fval=FVAL_ZERO, t0: int = 1, omit_y1: bool = False) -> None:
    n = base if kind == "startup" else {"terminal": 1, "descent": 2}[kind]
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
            l0 = coeff[m_i][0][0] + kv * coeff[m_i][1][0]
            l1 = coeff[m_i][0][1] + kv * coeff[m_i][1][1]
            s0, s1 = l0 + l1 * lo, l1 * (hi - lo)
            A[0], A[1] = ma(A[0], s0, M0), ma(A[1], s1, M0)
            if M1 is not None:
                A[1], A[2] = ma(A[1], s0, M1), ma(A[2], s1, M1)
        for m_i, fv in enumerate((st["fx"], st["fxn"], st["fy"])):
            l0, l1 = fval[m_i][0][0] + kv * fval[m_i][1][0], fval[m_i][0][1] + kv * fval[m_i][1][1]
            F[0], F[1] = va(F[0], vs(l0 + l1 * lo, fv)), va(F[1], vs(l1 * (hi - lo), fv))
        return F, A

    def tgt(t_v):
        if kind == "terminal":
            kv = t0 + t_v
            f, m = eval_u(sts[0], kv)
            for j, c in enumerate((4 * (1 + (kv - 1) * lo), 4 * (kv - 1) * (hi - lo))):
                f[j] = va(f[j], vs(c, sts[0]["h"]), -1)
            return f, m
        f, m = eval_u(sts[0] if kind != "startup" else sts[-1], base + t_v)
        if kind == "startup":
            return f, m
        g, p = eval_u(sts[1], base + t_v + 1)
        return {j: va(v, g[j], -1) for j, v in f.items()}, {j: ma(v, Q(-1), p[j]) for j, v in m.items()}

    if kind == "startup":
        f, m = tgt(0)
        ew = eb(dim, 0)
        m[0] = ma(m[0], Q(-1), out(ew, ew))
        ix = [*range(n + 2), 3*n + 1, *range(n + 2, 2*n + 2)]
        fv = [*range(n + 1), 2*n, *range(2*n + 1, 3*n + 1)]
        # Project only after checking that every retained slack and the target
        # have zero coefficients outside the retained coordinates.
        excluded = set(range(dim)) - set(ix)
        def supported(vec, mat):
            return (all(not x for i, x in enumerate(vec) if i not in fv)
                    and all(not any(mat[i]) for i in excluded))
        req(all(supported(f[j], m[j]) for j in f), "startup: target support")
        req(all(supported(v, b) and supported(v, c) for name, v, b, c in rows
                if name in cert["row_names"]), "startup: slack support")
        rows = [(s, [v[j] for j in fv], [[b[r][c] for c in ix] for r in ix], [[c[r][j2] for j2 in ix] for r in ix])
                for s, v, b, c in rows if s in cert["row_names"]]
        F = {(0, j): [Q(-1) * v[i] for i in fv] for j, v in f.items()}
        A = {(0, j): [[Q(-1) * m[j][r][c] for c in ix] for r in ix] for j in m}
        dim, nv = len(ix), len(fv)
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
    req(deg_t == (0 if kind == "startup" else 2), f"{kind}: polynomial degree")
    ws = [Q(w) for w in cert["weights"]]
    req(len(ws) == 2*(deg_t+1)*len(rows), f"{kind}: weight count")
    req(cert["row_names"] == [r[0] for r in rows] and all(w >= 0 for w in ws), f"{kind}: bad weights")
    mats = {bn: [[Q(x) for x in r] for r in m] for bn, m in cert["matrices"].items()}
    blocks = {"M0": 2, "Ms": 1} if deg_t == 0 else {"M0": 4, "Mt": 2, "Ms": 2, "Mts": 1}
    req(mats.keys() == blocks.keys() and all(len(mats[k]) == dim*v for k, v in blocks.items()),
        f"{kind}: Gram block dimensions")
    for bn, mat in mats.items():
        ldlt(mat, f"{kind}[{lo},{hi}]@{base}:{bn}")

    Qs = {}
    n_rows = len(rows)
    for a in range(deg_t + 1):
        rf0, rf1 = F[(a, 0)][:], F[(a, 1)][:]
        q0, q1, q2 = [r[:] for r in A[(a, 0)]], [r[:] for r in A[(a, 1)]], [r[:] for r in A[(a, 2)]]
        req(not any(F[(a, 2)]), f"{kind}: quadratic function balance")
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
    started = time.perf_counter()
    STATS.update(certs=0, matrices=0)
    rho = Q(373, 204)
    for filename, lo, hi, start in (
        ("01_underrelaxed_1_3_to_1.json", Q(1, 3), Q(1), 8),
        ("02_overrelaxed_1_to_phi.json", Q(1), Q(81, 50), 7),
    ):
        bundle = json.loads((CERT_DIR / filename).read_bytes())
        names = [f"N{n}" for n in range(3, start)]
        req(set(bundle) == {*names, "startup", "descent", "terminal"}, f"{filename}: inventory")
        for name in names:
            check_fixed(name, bundle[name], lo, hi, rho, eliminate_initial_point=True)
        if start == 8:
            # Each feature has (constant, lambda slope) for k^0 and k^1.
            c0 = [(-36, 0), (8, -24), (0, 184), (0, -520), (4, 360), (-2, -498), (263, 459)]
            c1 = [(0, 0), (0, 0), (0, 2), (0, 110), (1, -36), (19, 36), (232, -123)]
            coeff = [[(Q(a,128), Q(b,128)), (Q(c,64), Q(d,64))]
                     for (a,b), (c,d) in zip(c0, c1, strict=True)]
            alpha = Q(5, 16)
            shifts = [((0, 0), (-alpha, 1)), ((0, 0), (alpha, 0)), ((0, 0), (0, -1))]
            terminal = 8
        else:
            # Interpolate the two endpoint vectors separately at each order in k.
            left = [(-64,0), (0,0), (0,0), (-443,139), (101,-26), (-159,26), (1091,-200)]
            right = [(-64,0), (-19,0), (0,0), (-525,197), (149,-25), (-109,25), (1760,-337)]
            coeff = []
            for lhs, rhs in zip(left, right, strict=True):
                feature = []
                for a, b in zip(lhs, rhs, strict=True):
                    slope = Q(b-a, 64)/(hi-lo)
                    feature.append((Q(a,64)-lo*slope, slope))
                coeff.append(feature)
            shifts, terminal = FVAL_ZERO, 1
        for kind in ("startup", "descent", "terminal"):
            base = terminal if kind == "terminal" else start
            check_link(rho, lo, hi, base, kind, bundle[kind], coeff=coeff, fval=shifts,
                       t0=terminal, omit_y1=start == 8 and kind == "descent")
        print(f"{filename}: verified {len(bundle)} certificates")
    req(STATS["certs"] == 15, "incomplete certificate replay")
    print(f"Verified {STATS['certs']} certificates and {STATS['matrices']} PSD matrices "
          f"by exact LDL^T in {time.perf_counter()-started:.2f}s.")


if __name__ == "__main__":
    replay_all()
