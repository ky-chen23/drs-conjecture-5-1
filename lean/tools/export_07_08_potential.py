"""Export the common bridge chain and four split cells up to the golden ratio.

The 19 common and 4*35 cell bridges remain separate Lean modules, with matrix
shards bounded by the shared emitter. Intermediate integer models are cached in
lean/.lake/potential rather than copied into the committed certificate sources.
"""
from fractions import Fraction as Q
import json

from potential_export_core import REPO_ROOT, export_link, rc
from potential_lean_export import PotentialEmitter


def main():
    rho, lo, hi = Q(373, 204), Q(7, 5), Q(81, 50)
    sources = {num: REPO_ROOT/'certificates'/name for num, name in [
        ('07', '07_interval_7_5_to_phi_base.json'),
        ('08', '08_interval_7_5_to_phi_split.json')]}
    bundles = {num: json.loads(path.read_text(encoding='utf-8')) for num, path in sources.items()}
    audit, models = {'07': [], '08': []}, {'07': {}, '08': {}}
    cache = REPO_ROOT/'lean'/'.lake'/'potential'
    cache.mkdir(parents=True, exist_ok=True)

    def save(num):
        paths = list((REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/f'Potential{num}').rglob('*.lean'))
        (cache/f'{num}_integer.json').write_text(json.dumps({
            'source': sources[num].name, 'links': models[num],
        }, indent=2)+'\n', encoding='utf-8')
        (REPO_ROOT/'lean'/'tools'/f'potential_{num}_audit.json').write_text(json.dumps({
            'source': sources[num].name, 'links': audit[num],
            'max_module_bytes': max(p.stat().st_size for p in paths),
        }, indent=2)+'\n', encoding='utf-8')
        print('Saved bundle', num, 'links:', len(models[num]), 'modules:', len(paths), flush=True)

    def emit(num, group, lower, upper, kind, base, stem, cert, delta=Q(0), future=Q(0), **kwargs):
        emitter = PotentialEmitter(
            REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/f'Potential{num}'/group,
            f'DrsConjecture.Certs.Potential{num}.{group}.', 'export_07_08_potential.py')
        key = f'{group.lower()}/{stem.lower()}'
        rc.replay_potential_link(rho, lower, upper, base, kind, cert, delta, future, **kwargs)
        model = export_link(rho, lower, upper, base, kind, cert,
                            gradient_delta=delta, next_delta=future, **kwargs)
        extras = dict(group=group, delta=str(delta), next_delta=str(future),
                      terminal_start=kwargs.get('terminal_start', 1),
                      retained=kwargs.get('last_smooth_outputs', 1),
                      include_g_minimum=kwargs.get('include_g_minimum', False),
                      omit_next_smooth_output=kwargs.get('omit_next_smooth_output', False),
                      data_module=f'Potential{num}.{group}.{stem}')
        model.update(extras)
        models[num][key] = model
        rec = emitter.emit_link(key, model, stem=stem, name=f'cert_{num}_{group.lower()}_{stem.lower()}')
        rec.update(extras)
        audit[num].append(rec)
        print('Exported verified integer tables:', num, key, flush=True)

    common = bundles['07']
    rc.require(set(common['bridge']) == {str(k) for k in range(45, 64)}, 'common bridge range')
    emit('07', 'Common', lo, hi, 'terminal', 1, 'Terminal', common['terminal'])
    emit('07', 'Common', lo, hi, 'descent', 64, 'Descent', common['descent'])
    for k in range(45, 64):
        step = common['bridge'][str(k)]
        rc.require(Q(step['delta']) == Q(step['next_delta']) == 0, 'common bridge delta')
        emit('07', 'Common', lo, hi, 'bridge', k, f'Bridge{k}', step['cert'])
    save('07')

    ends = [lo, Q(29, 20), Q(3, 2), Q(39, 25), hi]
    for cell_id, (lower, upper, cell) in enumerate(zip(ends[:-1], ends[1:], bundles['08']['cells'], strict=True)):
        rc.require((Q(cell['lo']), Q(cell['hi'])) == (lower, upper), 'split cell range')
        rc.require(set(cell['links']) == {str(k) for k in range(10, 45)}, 'split bridge range')
        delta = Q(0)
        for k in range(44, 9, -1):
            step = cell['links'][str(k)]
            current = Q(step['delta'])
            rc.require(Q(step['next_delta']) == delta and current >= 0, 'split bridge delta chain')
            emit('08', f'Cell{cell_id}', lower, upper, 'bridge', k, f'Bridge{k}',
                 step['cert'], current, delta, include_g_minimum=True)
            delta = current
        startup = cell['startup']
        rc.require(startup['k'] == 10 and startup['retained'] == 1, 'split startup metadata')
        emit('08', f'Cell{cell_id}', lower, upper, 'startup', 10, 'Startup',
             startup['cert'], delta, include_g_minimum=True, last_smooth_outputs=1)
        save('08')


if __name__ == '__main__':
    main()
