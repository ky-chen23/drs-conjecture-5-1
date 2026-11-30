"""Export bundle 04's redistributed-potential links with exact delta chains."""
from fractions import Fraction as Q
import json

from potential_export_core import REPO_ROOT, export_link, rc
from potential_lean_export import PotentialEmitter


def main():
    source = REPO_ROOT/'certificates'/'04_interval_7_9_to_1_tail.json'
    bundle = json.loads(source.read_text(encoding='utf-8'))
    rho = Q(373, 204)
    rc.require(Q(bundle['rho']) == rho and len(bundle['cells']) == 2, 'bundle 04 metadata')
    audit, models = [], {}
    parameters = [(Q(7, 9), Q(8, 9), Q(-9, 32), Q(53, 64)),
                  (Q(8, 9), Q(1), Q(-17, 64), Q(47, 64))]
    for cell_id, (cell, (lo, hi, p, q)) in enumerate(zip(bundle['cells'], parameters, strict=True)):
        rc.require((Q(cell['lo']), Q(cell['hi'])) == (lo, hi), 'bundle 04 range')
        coeffs = [[[Q(x) for x in pair] for pair in feature] for feature in cell['coefficients']]
        rc.require(coeffs == [
            [[p, Q(0)], [Q(0), Q(0)]], [[Q(0), Q(0)], [Q(0), Q(0)]],
            [[Q(0), Q(0)], [Q(0), Q(1, 2)+p]], [[Q(0), Q(0)], [q, Q(0)]],
            [[Q(0), Q(0)], [Q(0), Q(0)]], [[Q(0), Q(0)], [Q(1, 2), Q(0)]],
            [[Q(0), Q(0)], [Q(0), Q(0)]],
        ], 'bundle 04 potential parameter mismatch')
        potential = (coeffs, rc.FVAL_SHARED)
        group = f'Potential04.Cell{cell_id}'
        emitter = PotentialEmitter(REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/'Potential04'/f'Cell{cell_id}',
                                   f'DrsConjecture.Certs.{group}.', 'export_04_potential.py')
        startup, tail = cell['startup'], cell['tail']
        delta = Q(startup['delta'])
        rc.require(delta >= 0 and set(cell['bridges']) == {str(k) for k in range(10, tail)},
                   'bundle 04 bridge range/delta')

        def emit(kind, base, stem, cert, current=Q(0), future=Q(0), **kwargs):
            key = f'cell{cell_id}/{stem.lower()}'
            kwargs['potential'] = potential
            rc.replay_potential_link(rho, lo, hi, base, kind, cert, current, future, **kwargs)
            model = export_link(rho, lo, hi, base, kind, cert,
                                gradient_delta=current, next_delta=future, **kwargs)
            extras = dict(cell=cell_id, delta=str(current), next_delta=str(future),
                          terminal_start=kwargs.get('terminal_start', 1),
                          retained=kwargs.get('last_smooth_outputs', 1), p=str(p), q=str(q),
                          include_g_minimum=kwargs.get('include_g_minimum', False),
                          omit_next_smooth_output=kwargs.get('omit_next_smooth_output', False),
                          data_module=f'{group}.{stem}', coefficients=cell['coefficients'])
            model.update(extras)
            models[key] = model
            rec = emitter.emit_link(key, model, stem=stem, name=f'cert_04_cell{cell_id}_{stem.lower()}')
            rec.update(extras)
            audit.append(rec)
            print('Exported verified integer tables:', key, flush=True)

        emit('startup', 10, 'Startup', startup['cert'], delta,
             last_smooth_outputs=startup['retained'], include_g_minimum=startup['include_g_minimum'])
        for k in range(10, tail):
            step = cell['bridges'][str(k)]
            future = Q(step['next_delta'])
            rc.require(Q(step['delta']) == delta and future >= 0, 'bundle 04 delta chain')
            emit('bridge', k, f'Bridge{k}', step['cert'], delta, future, omit_next_smooth_output=True)
            delta = future
        rc.require(delta == 0, 'bundle 04 final delta')
        emit('descent', tail, 'Descent', cell['descent'], omit_next_smooth_output=True)
        emit('terminal', 10, 'Terminal', cell['terminal'], terminal_start=10)
    out = REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/'Potential04'
    paths = list(out.rglob('*.lean'))
    cache = REPO_ROOT/'lean'/'.lake'/'potential'
    cache.mkdir(parents=True, exist_ok=True)
    (cache/'04_integer.json').write_text(json.dumps({'source': source.name, 'links': models}, indent=2)+'\n', encoding='utf-8')
    (REPO_ROOT/'lean'/'tools'/'potential_04_audit.json').write_text(json.dumps({
        'source': source.name, 'links': audit,
        'max_module_bytes': max(p.stat().st_size for p in paths),
    }, indent=2)+'\n', encoding='utf-8')
    print('Modules:', len(paths), 'Maximum bytes:', max(p.stat().st_size for p in paths), flush=True)


if __name__ == '__main__':
    main()
