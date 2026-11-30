"""Generate semantic target wrappers for bundles 04, 07, and 08.

The generated theorem uses only a concrete native coefficient check and the
kernel-proved sparse-polynomial/trajectory interpretation. It makes no PSD claim.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT/'lean'/'DrsConjecture'/'Certs'


def emit(bundle, d):
    kind,base,name = d['kind'],d['base'],d['name']
    lo,dl = Q(d['lo']),Q(d['hi'])-Q(d['lo'])
    delta,next_delta = Q(d['delta']),Q(d['next_delta'])
    start=d['terminal_start']
    full_n=base if kind=='startup' else (1 if kind=='terminal' else 2)
    steps=(0,) if kind=='terminal' else ((base-1,) if kind=='startup' else (0,1))
    parametric=kind in ('descent','terminal')
    polynomial_time=f'(add (const {start if kind=="terminal" else base}) varT)' if parametric else f'(const {base})'
    next_time=f'(add {polynomial_time} (const 1))'
    real_time=f'({start if kind=="terminal" else base}+t)' if parametric else str(base)
    next_real=f'({real_time}+1)'
    is_red=bundle=='04'
    energy='redistributedEnergy' if is_red else 'overEnergy'
    params=f'({lo}) ({dl})'+(f' ({d["p"]}) ({d["q"]})' if is_red else '')
    make_energy=lambda idx,k,de:f'{energy} {full_n} {idx} {params} {k} ({de})'
    if kind=='startup':
        model=f'(initial {base}).diff ({make_energy(base-1,polynomial_time,delta)})'
    elif kind in ('bridge','descent'):
        model=f'({make_energy(0,polynomial_time,delta)}).diff\n    ({make_energy(1,next_time,next_delta)})'
    else:
        model=f'({make_energy(0,polynomial_time,delta)}).diff\n    (objective 1 0 {polynomial_time} (relaxation ({lo}) ({dl})))'
    modelname=name+'_model'
    is_start=kind=='startup'
    projection=f'potential{bundle}_startup10' if is_start else ''
    embeddings=f'{projection}_coord {projection}_value' if is_start else '(Function.Embedding.refl _) (Function.Embedding.refl _)'
    module=d['data_module']
    imports=['DrsConjecture.PotentialTargetCheck','DrsConjecture.PotentialPolyLinks',f'DrsConjecture.Certs.{module}_target']
    if is_start: imports.append('DrsConjecture.PotentialLaterProjection')
    t='t' if parametric else '0'
    arguments='(t s : ℝ)' if parametric else '(s : ℝ)'
    factor=f'{d["coefficient_scale"]}*{d["weight_scale"]}'
    atoms=d['nv']+d['dim']**2
    fv=f'(potentialValues C {full_n})'; u=f'(potentialBasis C {full_n})'
    z=f'(potentialAtoms {fv} {u})' if not is_start else (
        f'(potentialAtoms (fun i => potentialValues C {base} ({projection}_value i))\n        '
        f'(fun i => potentialBasis C {base} ({projection}_coord i)))')
    U=(f'U_redistributed_at C ({d["p"]}) ({d["q"]})' if is_red else 'U_over_at C')
    rate=f'4*(1+({real_time}-1)*C.lam)*(C.f (C.y 0)+C.g (C.y 0))'
    E=lambda k,idx,de:f'({U} {k} {idx}+({de})*‖C.a {idx}‖^2)'
    if is_start: rhs=f'(‖C.w 0‖^2-{E(real_time,base-1,delta)})'
    elif kind=='terminal':rhs=f'({E(real_time,0,delta)}-{rate})'
    else:rhs=f'({E(real_time,0,delta)}-{E(next_real,1,next_delta)})'
    lines=['import '+p for p in imports]+['','namespace DrsConjecture','','open PotentialPoly','',
        f'private def {modelname} := {model}','',f'private theorem {name}_model_checked :',
        f'    checkTarget {name}_target ({factor}) {modelname}',
        f'      {embeddings} = true := by native_decide','',
        'variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]','',
        f'theorem {name}_target_realizes (C : CanonicalDrs H) {arguments}',
        f'    (hlam : C.lam = ({lo}:ℝ)+s*({dl}:ℝ)) :',
        f'    potentialEval (fun a b => potentialDot {name}_target',
        f'      ((a.val*3+b.val)*{atoms}) {z}) {t} s =',
        f'      ({factor}:ℝ) * {rhs} := by',
        f'  have h := checkTarget_sound _ _ _ _ _ {name}_model_checked {fv} {u} {t} s',
        '  refine h.trans ?_',
        f'  have hl : (({lo}:ℚ):ℝ)+s*(({dl}:ℚ):ℝ) = C.lam := by',
        '    rw [hlam]','    norm_num',
        f'  simp only [{modelname}, Target.realize_diff, PotentialTargetData.eval_sub]']
    if is_start:lines.append('  rw [initial_eval]')
    for idx in steps:
        tm=next_time if idx==1 else polynomial_time
        de=next_delta if idx==1 else delta
        lines.append(f'  rw [{energy}_eval C (by decide : {idx} < {full_n}) {params} {tm} ({de}) {t} s hl]')
    if kind=='terminal':lines.append(f'  rw [objective_eval C (by decide : 0 < 1) ({lo}) ({dl}) {polynomial_time} t s hl]')
    lines += ['  norm_num [eval_const, eval_add, eval_varT]','','end DrsConjecture','']
    path=BASE/Path(*module.split('.'))
    path=path.with_name(path.name+'Target.lean')
    path.write_text('\n'.join(lines),encoding='utf-8')
    return path


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bundles',nargs='*',default=['04','07','08'])
    args=parser.parse_args()
    for bundle in args.bundles:
        audit_path=ROOT/'lean'/'tools'/f'potential_{bundle}_audit.json'
        data=json.loads(audit_path.read_text())
        paths=[emit(bundle,d) for d in data['links']]
        print(bundle,'semantic target modules:',len(paths),flush=True)


if __name__=='__main__':main()
