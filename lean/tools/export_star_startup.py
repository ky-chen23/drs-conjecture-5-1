"""Exact star startups: 33 quadratic Bernstein intervals and one endpoint.

The checked matrices are expressed in CertEngine's full trajectory basis.
Before emission, their polynomial is compared entrywise with the independently
constructed reduced star matrix from verifier.small_relaxation (not sampled
on a single scalar orbit).  All 100 controls pass the integer Bareiss checker.
"""
from fractions import Fraction as Q
from math import lcm
import argparse
import json

from potential_export_core import REPO_ROOT, bareiss_psd_check, rc
from potential_lean_export import PotentialEmitter
from verifier.small_relaxation import _star_scaled_residual


def startup_theorem(n, c):
    params = '(hlam : C.lam = 1 / 3)' if n == 9 else f'(hlo : 3 / {n} ≤ C.lam) (hhi : C.lam ≤ 3 / {n-1})'
    body = f'''
theorem star_N{n}_startup {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) (hr : C.r = 64 / 35) {params} :
    W_pot C {n-1} ≤ ‖C.w 0‖^2 := by
'''
    if n == 9:
        body += f'''  apply correctedBernstein_sound_W star_N9 star_N9_ok rfl C hr 0
    (by norm_num) (by norm_num)
  simpa [star_N9, star_N9_data] using hlam
'''
    else:
        body += f'''  apply correctedBernstein_sound_W_interval star_N{n} star_N{n}_ok rfl (by decide) C hr
  · convert hlo using 1; norm_num [star_N{n}, star_N{n}_data]
  · convert hhi using 1; norm_num [star_N{n}, star_N{n}_data]
'''
    return body


def build_star(n):
    k, dim = n-1, 2*n+1
    lo, hi = Q(3, n), min(Q(1, 3), Q(3, n-1))
    den = lcm(lo.denominator, hi.denominator)
    ln, dn = int(lo*den), int((hi-lo)*den)
    rows = []
    for i in range(k):
        for f in (True, False):
            rows.append((f, 0, i+1, lo, hi))
            shift = Q(0) if f else Q(1, k-i)
            rows.append((f, i+1, k+1, lo*k/(k-i)+shift, hi*k/(k-i)+shift))
            rows.append((f, k+1, i+1, lo*i/(k-i)+shift, hi*i/(k-i)+shift))
    sw = lcm(*(v.denominator for row in rows for v in row[3:]))
    rows = [(f,i,j,int(a*sw),int(b*sw)) for f,i,j,a,b in rows]
    rhoN, rhoD = 64, 35
    sb = 4*rhoN*den*den
    def w(i, linear=False):
        out = [0]*dim
        if not linear: out[0] = 2*den
        for j in range(i):
            out[1+j] = out[1+n+j] = -(dn if linear else ln)
        return out
    def pos(f,i,linear=False):
        if i == 0: return [0]*dim
        out=w(i-1,linear)
        if not linear:
            out[i] -= den if f else 2*den
            if not f: out[n+i] -= den
        return out
    def grad(f,i): return (i if f else n+i) if i else None
    def val(f,i): return ((i-1) if f else n+i-1) if i else None
    w0,w1=w(k),w(k,True)
    d=[int(i in (1+k,1+n+k)) for i in range(dim)]
    cd=[k*ln*(k*ln+2*den),2*k*dn*(k*ln+den),k*k*dn*dn]
    mats=[[[0]*dim for _ in range(dim)] for _ in range(3)]
    for i in range(dim):
        for j in range(dim):
            mats[0][i][j] = sw*((sb if i==j==0 else 0)-rhoN*w0[i]*w0[j]-rhoN*cd[0]*d[i]*d[j]+((n-2)*ln*rhoD*den if i==j==1+k else 0))
            mats[1][i][j] = sw*(-rhoN*(w0[i]*w1[j]+w1[i]*w0[j])-rhoN*cd[1]*d[i]*d[j]+((n-2)*dn*rhoD*den if i==j==1+k else 0))
            mats[2][i][j] = sw*(-rhoN*w1[i]*w1[j]-rhoN*cd[2]*d[i]*d[j])
    fbal=[[0]*(2*n) for _ in range(2)]
    for b,coef in enumerate((ln,dn)):
        fbal[b][k]=fbal[b][n+k]=-4*rhoN*den*k*coef*sw
    for f,ii,jj,mu0,mu1 in rows:
        gi,gj=grad(f,ii),grad(f,jj)
        vi,vj=val(f,ii),val(f,jj)
        for b,mu in enumerate((mu0,mu1-mu0)):
            if vi is not None: fbal[b][vi] -= mu*sb
            if vj is not None: fbal[b][vj] += mu*sb
        r0,r1={},{}
        for linear,rmat in [(False,r0),(True,r1)]:
            pi,pj=pos(f,ii,linear),pos(f,jj,linear)
            if gj is not None:
                for a in range(dim):
                    inc=rhoN*(pi[a]-pj[a])
                    rmat[gj,a]=rmat.get((gj,a),0)+inc
                    rmat[a,gj]=rmat.get((a,gj),0)+inc
        if f:
            dg={}
            if gi is not None: dg[gi]=dg.get(gi,0)+1
            if gj is not None: dg[gj]=dg.get(gj,0)-1
            for a,x in dg.items():
                for b,y in dg.items(): r0[a,b]=r0.get((a,b),0)+rhoD*den*x*y
        for (i,j),v in r0.items():
            mats[0][i][j] += mu0*den*v
            mats[1][i][j] += (mu1-mu0)*den*v
        for (i,j),v in r1.items():
            mats[1][i][j] += mu0*den*v
            mats[2][i][j] += (mu1-mu0)*den*v
    rc.require(not any(x for v in fbal for x in v), f'star {n}: function balance')
    # Lift the independent reduced basis (a_i, d_i-d_k) to the doubled-gradient
    # basis (w_0, 2a_i, 2xi_i) used by the proved corrected-startup engine.
    transform=[{} for _ in range(dim)]
    for i in range(n): transform[1+i][i]=Q(1,2)
    for i in range(k):
        for col,sgn in [(1+i,1),(1+n+i,1),(1+k,-1),(1+n+k,-1)]:
            transform[col][n+i]=Q(sgn,2)
    for t in (Q(0),Q(1,2),Q(1)):
        reduced=_star_scaled_residual(n,lo+t*(hi-lo),Q(64,35))
        for i in range(dim):
            for j in range(dim):
                actual=sum(x*y*reduced[a][b] for a,x in transform[i].items() for b,y in transform[j].items())
                expected=Q(mats[0][i][j]+t*mats[1][i][j]+t*t*mats[2][i][j],sb*sw)
                rc.require(actual==expected, f'star {n}: lifted matrix mismatch ({i},{j}) at {t}')
    controls=[mats[0]] if n==9 else [mats[0],
        [[2*mats[0][i][j]+mats[1][i][j] for j in range(dim)]for i in range(dim)],
        [[sum(m[i][j]for m in mats) for j in range(dim)]for i in range(dim)]]
    if n==9: rc.require(not any(x for m in mats[1:] for row in m for x in row),'endpoint is not constant')
    for i,m in enumerate(controls):
        rc.require(bareiss_psd_check(dim,[x for row in m for x in row]),f'star {n}: control {i} PSD')
    return dict(n=n,loN=ln,dlN=dn,loD=den,Sw=sw,rows=rows,controls=controls,lo=str(lo),hi=str(hi))


def emit_aggregate():
    """Reproduce the certificate aggregation; pure coverage/induction is separate."""
    imports = 'import DrsConjecture.StarStartupTail\n'
    imports += ''.join(f'import DrsConjecture.Certs.StarStartup.N{n}\n' for n in range(9,43))
    body = '''namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The 33 interval startups and singleton cover the entire star band. -/
theorem star_startup_exists (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) :
    ∃ n : ℕ, 9 ≤ n ∧ n ≤ 42 ∧ 3 ≤ (n : ℝ) * C.lam ∧
      ((n-1 : ℕ) : ℝ) * C.lam < 3 ∧ W_pot C (n-1) ≤ ‖C.w 0‖^2 := by
  apply star_startup_exists_of_local C hlo hhi (star_N9_startup C hr)
  intro n hnlo hnhi hlo' hhi'
'''
    body += '  have hn : ' + ' ∨ '.join(f'n = {n}' for n in range(10,43)) + ' := by omega\n'
    body += '  rcases hn with ' + ' | '.join('rfl' for _ in range(10,43)) + '\n'
    for n in range(10,43):
        body += f"  · exact star_N{n}_startup C hr hlo' hhi'\n"
    body += '''
/-- The star startups and shifted analytic descent close every horizon with
`(N+1)*lambda ≥ 3`. Shorter horizons belong to the finite-prefix budget. -/
theorem canonical_star_tail_at_cap (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) (N : ℕ)
    (hN : 3 ≤ ((N : ℝ)+1)*C.lam) :
    4*(1+(N : ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  obtain ⟨n, hn9, _, hnlam, hprev, hstart⟩ := star_startup_exists C hr hlo hhi
  exact canonical_star_tail_of_startup C hr hhi n hn9 hnlam hprev hstart N hN

/-- The canonical star tail for the full allowed smoothness range. -/
theorem canonical_star_tail (C : CanonicalDrs H) (hr : C.r ≤ 2*Real.sqrt 2-1)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3) (N : ℕ)
    (hN : 3 ≤ ((N : ℝ)+1)*C.lam) :
    4*(1+(N : ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  have hr_cap : C.r ≤ 64/35 := le_trans hr (le_of_lt r_star_lt_64_35)
  exact canonical_star_tail_at_cap (C.widenSmooth hr_cap) rfl hlo hhi N hN

end DrsConjecture
'''
    (REPO_ROOT/'lean'/'DrsConjecture'/'StarStartup.lean').write_text(imports+'\n'+body,encoding='utf-8')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--first',type=int,default=9)
    parser.add_argument('--last',type=int,default=42)
    args=parser.parse_args()
    if not 9 <= args.first <= args.last <= 42:
        parser.error("the startup horizons must satisfy 9 ≤ first ≤ last ≤ 42")
    emitter=PotentialEmitter(REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/'StarStartup',
                             'DrsConjecture.Certs.StarStartup.','export_star_startup.py')
    audit=[]
    for n in range(args.first,args.last+1):
        c=build_star(n)
        imports=['DrsConjecture.CorrectedBernstein']
        for i,m in enumerate(c['controls']):
            imports.append(emitter.emit_array(f'N{n}_B{i}',f'star_N{n}_B{i}',
                [x for row in m for x in row],2*n+1,decimal_rows=True))
        rows=' '.join(str(v) for f,i,j,a,b in c['rows'] for v in (int(f),i,j,a,b))
        body=f'''def star_N{n}_data : CorrectedCertData where
  n := {n}
  ka := {n-2}
  loN := {c['loN']}
  dlN := {c['dlN']}
  loD := {c['loD']}
  rhoN := 64
  rhoD := 35
  Sw := {c['Sw']}
  SM := 1
  rows := parseLinkRows "{rows}"
  M0 := #[]
  Ms := #[]

def star_N{n} : CorrectedBernsteinData where
  data := star_N{n}_data
  constant := {str(n==9).lower()}
  B0 := star_N{n}_B0
'''
        if n!=9: body+=f'  B1 := star_N{n}_B1\n  B2 := star_N{n}_B2\n'
        body+=f'\ntheorem star_N{n}_ok : checkCorrectedBernstein star_N{n} = true := by native_decide\n'
        body+=startup_theorem(n,c)
        emitter.write_module(f'N{n}',imports,body)
        audit.append({k:v for k,v in c.items()if k not in ('rows','controls')}|{'matrices':len(c['controls'])})
        print(f'Exported star n={n} [{c["lo"]},{c["hi"]}], {len(c["controls"])} matrices',flush=True)
    audit_path = REPO_ROOT/'lean'/'tools'/'star_startup_audit.json'
    existing = json.loads(audit_path.read_text(encoding='utf-8')) if audit_path.exists() else []
    records = {row['n']: row for row in [*existing, *audit]}
    audit_path.write_text(json.dumps([records[n] for n in sorted(records)],indent=2)+'\n',encoding='utf-8')
    if args.first == 9 and args.last == 42:
        emit_aggregate()


if __name__=='__main__':
    main()
