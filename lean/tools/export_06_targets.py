"""Generate the semantic target checks for the seven potential links in bundle 06."""
from fractions import Fraction as Q
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'lean'/'DrsConjecture'/'Certs'/'Potential06'


def main():
    audit=json.loads((ROOT/'lean'/'tools'/'potential_06_audit.json').read_text())
    for d in audit['links']:
        stem,name,n,kind=d['stem'],d['name'],d['base'],d['kind']
        lo=Q(d['lo']); dl=Q(d['hi'])-lo
        lower=str(lo); width=str(dl)
        scale,weight=d['coefficient_scale'],d['weight_scale']
        atom=d['nv']+d['dim']**2
        projection=kind=='startup'
        coeffname=name+'_model'
        k=f'(add (const {n}) varT)'
        if kind=='startup':
            model=f'(initial {n}).diff (overEnergy {n} {n-1} ({lower}) ({width}) (const {n}) 0)'
        elif kind=='descent':
            model=f'(overEnergy 2 0 ({lower}) ({width}) {k} 0).diff\n    (overEnergy 2 1 ({lower}) ({width}) (add {k} (const 1)) 0)'
        else:
            model=f'(overEnergy 1 0 ({lower}) ({width}) (add (const 1) varT) 0).diff\n    (objective 1 0 (add (const 1) varT) (relaxation ({lower}) ({width})))'
        emb=f'potential06_startup{n}_coord potential06_startup{n}_value' if projection else '(Function.Embedding.refl _) (Function.Embedding.refl _)'
        imports=['DrsConjecture.PotentialTargetCheck',f'DrsConjecture.Certs.Potential06.{stem}_target']
        if projection:imports.append('DrsConjecture.Potential06Projection')
        lines=['import '+p for p in imports]+['','namespace DrsConjecture','','open PotentialPoly','',
            f'private def {coeffname} := {model}','',f'private theorem {name}_model_checked :',
            f'    checkTarget {name}_target ({scale}*{weight}) {coeffname}',f'      {emb} = true := by native_decide','',
            'variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]','']
        t='0' if projection else 't'
        params='(s : ℝ)' if projection else '(t s : ℝ)'
        basis=f'(potentialBasis C {n})' if projection else f'(potentialBasis C {2 if kind=="descent" else 1})'
        vals=f'(potentialValues C {n})' if projection else f'(potentialValues C {2 if kind=="descent" else 1})'
        atoms=(f'(potentialAtoms (fun i => potentialValues C {n} (potential06_startup{n}_value i))\n        '
               f'(fun i => potentialBasis C {n} (potential06_startup{n}_coord i)))') if projection else f'(potentialAtoms {vals} {basis})'
        rhs=f'(‖C.w 0‖^2 - U_over_at C {n} {n-1})' if projection else (
            f'(U_over_at C ({n}+t) 0 - U_over_at C ({n+1}+t) 1)' if kind=='descent' else
            '(U_over_at C (1+t) 0 - 4*(1+t*C.lam)*(C.f (C.y 0)+C.g (C.y 0)))')
        lines += [f'theorem {name}_target_realizes (C : CanonicalDrs H) {params}',
            f'    (hlam : C.lam = {lower}+s/{dl.denominator}) :',
            f'    potentialEval (fun a b => potentialDot {name}_target',
            f'      ((a.val*3+b.val)*{atom}) {atoms}) {t} s =',
            f'      ({scale}*{weight} : ℝ) * {rhs} := by',
            f'  have h := checkTarget_sound _ _ _ _ _ {name}_model_checked',
            f'    {vals} {basis} {t} s',
            '  refine h.trans ?_',
            f'  have hl : (({lower}:ℚ):ℝ) + s * (({width}:ℚ):ℝ) = C.lam := by',
            '    rw [hlam]','    norm_num','    ring',
            f'  simp only [{coeffname}, Target.realize_diff, realize_overEnergy,']
        if projection:
            lines += ['    realize_initial, hl, eval_const, Rat.cast_ofNat, Rat.cast_zero,',
                '    Int.cast_mul, Int.cast_ofNat]',
                '  rw [U_over_at_eq_general]',
                f'  have hw : potentialVector {basis} (potentialUnit {3*n+2} 0) = C.w 0 := by',
                f'    rw [potentialVector_unit _ (by decide : 0 < {3*n+2}), potentialBasis_zero]',
                f'  rw [potential_startup_target_eq _ _ _ _ (potentialLocalState_realizes C (by decide : {n-1} < {n})) _ hw]',
                '  simp']
        elif kind=='descent':
            lines += ['    hl, eval_add, eval_varT, eval_const, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero,',
                '    Int.cast_mul, Int.cast_ofNat]',
                f'  rw [show ({n+1}:ℝ)+t = {n}+t+1 by ring, U_over_at_eq_general, U_over_at_eq_general]',
                '  rw [potential_descent_target_eq C _ _ _ _ (potentialLocalState_realizes C (by decide : 0 < 2))',
                f'    (potentialLocalState_realizes C (by decide : 0+1 < 2)) overCoefficients (fun _ _ _ => 0) {n} t]']
        else:
            lines += ['    realize_objective, eval_relaxation, hl, eval_add, eval_varT, eval_const,',
                '    Rat.cast_one, Rat.cast_zero, Int.cast_mul, Int.cast_ofNat]',
                '  have hterm := potential_terminal_target_eq C (potentialBasis C 1) (potentialValues C 1)',
                '    (potentialLocalState 1 C.lam 0) (potentialLocalState_realizes C (by decide : 0 < 1))',
                '    overCoefficients (fun _ _ _ => 0) (1+t) 0',
                '  rw [hterm, U_over_at_eq_general]',
                '  simp only [zero_mul, add_zero, add_sub_cancel_left]']
        lines+=['','end DrsConjecture','']
        (OUT/(stem+'Target.lean')).write_text('\n'.join(lines),encoding='utf-8')
        print('Wrote',stem+'Target.lean')


if __name__=='__main__':main()
