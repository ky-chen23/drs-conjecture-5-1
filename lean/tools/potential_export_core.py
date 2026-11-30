"""Exact integer export and replay for local potential certificates.

The JSON output is preparatory certificate data, NOT a Lean proof. All coefficients
are ascending in t, then s, and use the half-step coordinates of rational_core.
Only the standard library and the repository's exact rational verifier are used.
"""
from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import argparse
import hashlib
import json
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))
from verifier import rational_core as rc


def bareiss_psd_check(n: int, values: list[int]) -> bool:
    """Mirror IntLdlt.bareissPsdCheck, including exact divisibility checks."""
    if len(values) != n * n or any(values[i*n+j] != values[j*n+i]
                                  for i in range(n) for j in range(n)):
        return False
    a, prev = values[:], 1
    for _ in range(n):
        if prev <= 0:
            return False
        if not any(a):
            return True
        p = max(range(n - 1, -1, -1), key=lambda i: a[i*n+i])
        pivot = a[p*n+p]
        if pivot <= 0:
            return False
        b = []
        for i in range(n):
            for j in range(n):
                num = pivot * a[i*n+j] - a[i*n+p] * a[j*n+p]
                value, rem = divmod(num, prev)
                if rem:
                    return False
                b.append(value)
        a, prev = b, pivot
    return prev > 0 and not any(a)


def build_link_model(rho: Q, lo: Q, hi: Q, base: int, kind: str, cert: dict,
                     gradient_delta: Q = Q(0), next_delta: Q = Q(0), *,
                     include_g_minimum: bool = False, potential: tuple | None = None,
                     terminal_start: int = 1, last_smooth_outputs: int = 1,
                     omit_next_smooth_output: bool = False) -> tuple:
    """Rebuild the semantic target independently of the stored PSD matrices."""
    rc.require(kind in ('startup', 'bridge', 'descent', 'terminal'), 'invalid kind')
    rc.require(0 < rho and lo < hi and base >= 1, 'invalid parameters')
    n = base if kind == 'startup' else (1 if kind == 'terminal' else 2)
    dim, nv, rows, states = rc.build_local_model_s(
        n, Q(1)/(4*rho), lo, hi-lo, include_g_minimum=include_g_minimum)
    if omit_next_smooth_output:
        rc.require(kind in ('bridge', 'descent'), 'omit_next_smooth_output')
        rows = [row for row in rows if not
                (row[0].startswith('f:') and 'Y1' in row[0].split(':')[1:])]
    coeff, shifts = potential or (rc.U_OVERRELAXED_COEFF, rc.FVAL_ZERO)

    def energy(j, k):
        f, a = rc.eval_U_s_at_k(states[j], k, lo, hi-lo, coeff, shifts)
        delta = next_delta if kind == 'bridge' and j == 1 else gradient_delta
        grad = rc.vsub(states[j]['b'], states[j]['v'])
        a[0] = rc.m_add_scaled(a[0], delta, rc.outer(grad, grad))
        return f, a

    def target(t):
        if kind == 'terminal':
            k = terminal_start + t
            f, a = energy(0, k)
            for j, c in enumerate((4*(1+(k-1)*lo), 4*(k-1)*(hi-lo))):
                f[j] = rc.vsub(f[j], rc.vscale(c, states[0]['h']))
            return f, a
        f, a = energy(0, base+t)
        g, b = energy(1, base+t+1)
        return ({j: rc.vsub(f[j], g[j]) for j in range(3)},
                {j: rc.msub(a[j], b[j]) for j in range(3)})

    coord_indices, fv_indices = list(range(dim)), list(range(nv))
    if kind == 'startup':
        rc.require(0 <= last_smooth_outputs <= n, 'invalid retained output count')
        f, a = energy(n-1, n)
        ew = rc.vbasis(dim, 0)
        a[0] = rc.msub(a[0], rc.outer(ew, ew))
        coord_indices = [*range(n+2), *range(3*n+2-last_smooth_outputs, 3*n+2),
                         *range(n+2, 2*n+2)]
        fv_indices = [*range(n+1), *range(2*n+1-last_smooth_outputs, 2*n+1),
                      *range(2*n+1, 3*n+1)]

        def cut(mat):
            rc.require(all(not mat[i][j] for i in range(dim) for j in range(dim)
                           if i not in coord_indices or j not in coord_indices),
                       'matrix support lost during startup projection')
            return [[mat[i][j] for j in coord_indices] for i in coord_indices]

        def select(vec):
            rc.require(all(not x for i, x in enumerate(vec) if i not in fv_indices),
                       'function support lost during startup projection')
            return [vec[i] for i in fv_indices]

        rows = [(name, select(v), cut(b), cut(c)) for name, v, b, c in rows
                if name in cert['row_names']]
        f = {(0, j): select(rc.vscale(Q(-1), f[j])) for j in range(3)}
        a = {(0, j): cut(rc.mscale(Q(-1), a[j])) for j in range(3)}
        dim, nv = len(coord_indices), len(fv_indices)
    elif kind == 'bridge':
        f, a = target(0)
        f, a = {(0, j): f[j] for j in range(3)}, {(0, j): a[j] for j in range(3)}
    else:
        # eval_U_s_at_k is explicitly quadratic in k; this extractor also checks t=3.
        f, a = rc.extract_t_coeffs(target, dim, nv)
    rc.require(cert['row_names'] == [row[0] for row in rows], 'row ordering mismatch')
    deg_t = 0 if kind in ('startup', 'bridge') else 2
    rc.require(cert['deg_t'] == deg_t and cert['deg_s_multiplier'] == 1,
               'degree metadata mismatch')
    return dim, nv, rows, f, a, coord_indices, fv_indices


def integerize(values):
    scale = lcm(*(Q(x).denominator for x in values))
    return scale, [int(Q(x) * scale) for x in values]


def export_link(rho: Q, lo: Q, hi: Q, base: int, kind: str, cert: dict, **kwargs) -> dict:
    dim, nv, rows, f, a, coords, fvs = build_link_model(rho, lo, hi, base, kind, cert, **kwargs)
    deg = cert['deg_t']
    blocks = {
        'targetF': [x for t in range(deg+1) for s in range(3) for x in f[t,s]],
        'targetQ': [x for t in range(deg+1) for s in range(3) for row in a[t,s] for x in row],
        'rowF': [x for _, v, _, _ in rows for x in v],
        'rowQ': [x for _, _, a0, a1 in rows for mat in (a0, a1) for row in mat for x in row],
    }
    scale = lcm(*(x.denominator for block in blocks.values() for x in block))
    ws, weights = integerize([Q(w) for w in cert['weights']])
    matrices = {}
    for name, matrix in cert['matrices'].items():
        size = len(matrix)
        rc.require(all(len(row) == size for row in matrix), 'nonsquare '+name)
        ms, values = integerize([Q(x) for row in matrix for x in row])
        matrices[name] = {'size': size, 'scale': ms, 'values': values}
    out = {
        'format': 'potential-integer-v1', 'kind': kind, 'base': base,
        'rho': str(rho), 'lo': str(lo), 'hi': str(hi),
        'dim': dim, 'nv': nv, 'deg_t': deg, 'scale': scale, 'weightScale': ws,
        'row_names': [row[0] for row in rows], 'weights': weights,
        'coord_indices': coords, 'fv_indices': fvs,
        **{key: [int(x*scale) for x in val] for key, val in blocks.items()},
        'matrices': matrices,
    }
    check_integer_link(out)
    return out


def check_integer_link(c: dict) -> dict:
    """Check all coefficient identities using integers; no rational operations."""
    dim, nv, deg = c['dim'], c['nv'], c['deg_t']
    nr, scale, ws = len(c['row_names']), c['scale'], c['weightScale']
    rc.require(deg in (0, 2) and dim > 0 and nv > 0 and scale > 0 and ws > 0,
               'invalid integer metadata')
    sizes = {'weights': (deg+1)*2*nr, 'targetF': (deg+1)*3*nv,
             'targetQ': (deg+1)*3*dim*dim, 'rowF': nr*nv, 'rowQ': nr*2*dim*dim}
    for key, size in sizes.items():
        rc.require(len(c[key]) == size and all(type(x) is int for x in c[key]),
                   key+' shape/type mismatch')
    rc.require(all(w >= 0 for w in c['weights']), 'negative multiplier')
    expected = {'M0': 2*dim, 'Ms': dim} if deg == 0 else {
        'M0': 4*dim, 'Mt': 2*dim, 'Ms': 2*dim, 'Mts': dim}
    rc.require(set(c['matrices']) == set(expected), 'matrix names mismatch')
    for name, size in expected.items():
        m = c['matrices'][name]
        rc.require(m['size'] == size and type(m['scale']) is int and m['scale'] > 0,
                   name+' metadata mismatch')
        rc.require(all(type(v) is int for v in m['values']) and
                   bareiss_psd_check(size, m['values']), name+' Bareiss PSD failure')
    ms = lcm(*(m['scale'] for m in c['matrices'].values()))

    def block(name, p, q, i, j):
        m = c['matrices'][name]
        return m['values'][(p*dim+i)*m['size']+q*dim+j] * (ms//m['scale'])

    def sym(name, p, q, i, j):
        return block(name,p,q,i,j)+block(name,p,q,j,i)

    def gram(t, s, i, j):
        b = lambda name,p,q: block(name,p,q,i,j)
        z = lambda name,p,q: sym(name,p,q,i,j)
        if deg == 0:
            return (b('M0',0,0), z('M0',0,1)+b('Ms',0,0),
                    b('M0',1,1)-b('Ms',0,0))[s]
        return {
            (0,0): b('M0',0,0), (2,0): b('M0',1,1),
            (0,2): b('M0',2,2)-b('Ms',0,0),
            (2,2): b('M0',3,3)-b('Ms',1,1),
            (1,0): z('M0',0,1)+b('Mt',0,0),
            (0,1): z('M0',0,2)+b('Ms',0,0),
            (2,1): z('M0',1,3)+b('Ms',1,1),
            (1,2): z('M0',2,3)+b('Mt',1,1)-z('Ms',0,1)-b('Mts',0,0),
            (1,1): z('M0',0,3)+z('M0',1,2)+z('Mt',0,1)+z('Ms',0,1)+b('Mts',0,0),
        }[t,s]

    checks = 0
    for t in range(deg+1):
        w0 = c['weights'][2*t*nr:(2*t+1)*nr]
        dw = [c['weights'][(2*t+1)*nr+r]-w0[r] for r in range(nr)]
        for s in range(3):
            for j in range(nv):
                residual = ws*c['targetF'][(3*t+s)*nv+j]
                if s < 2:
                    residual -= sum(w*c['rowF'][r*nv+j] for r,w in enumerate((w0,dw)[s]))
                rc.require(residual == 0, f'function residual t={t},s={s},j={j}')
                checks += 1
            for i in range(dim):
                for j in range(dim):
                    residual = ws*c['targetQ'][((3*t+s)*dim+i)*dim+j]
                    for r in range(nr):
                        a0 = c['rowQ'][(2*r*dim+i)*dim+j]
                        a1 = c['rowQ'][((2*r+1)*dim+i)*dim+j]
                        residual -= (w0[r]*a0, w0[r]*a1+dw[r]*a0, dw[r]*a1)[s]
                    rc.require(residual*ms == gram(t,s,i,j)*scale*ws,
                               f'matrix residual t={t},s={s},i={i},j={j}')
                    checks += 1
    return {'coefficient_equalities': checks, 'bareiss_matrices': len(expected),
            'max_matrix_size': max(expected.values()), 'zero_residual': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    source = REPO_ROOT/'certificates'/'05_interval_1_to_6_5.json'
    raw = source.read_bytes()
    certs = json.loads(raw)
    exported = {}
    for kind, base in [('startup',6), ('descent',6), ('terminal',1)]:
        key = f'{kind}-{base}'
        exported[key] = export_link(Q(11,6),Q(1),Q(6,5),base,kind,certs[key])
        print(key, 'integer coefficient identities and Bareiss PSD: PASS', flush=True)
    out = {'source': source.name, 'sha256': hashlib.sha256(raw).hexdigest(), 'links': exported}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='utf-8')
        print('Wrote', args.output, args.output.stat().st_size, 'bytes')


if __name__ == '__main__':
    main()
