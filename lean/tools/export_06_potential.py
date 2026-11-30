"""Export all seven local potential links from certificate bundle 06.

The ranges and bases are copied from verify_interval_6_5_to_7_5, including
the three delayed startups.  Every rational model, replay table, PSD block,
and remainder conversion is checked with exact arithmetic before emission.
This script does not claim the resulting data alone proves a DRS bound.
"""
from fractions import Fraction as Q
import json

from potential_export_core import REPO_ROOT, export_link, rc
from potential_lean_export import PotentialEmitter

OUT = REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/'Potential06'
PREFIX = 'DrsConjecture.Certs.Potential06.'

# (kind, lower endpoint, upper endpoint, base, Lean module stem)
LINKS = [
    ('startup', '6/5', '7/5', 6, 'Startup6'),
    ('startup', '13/10', '7/5', 7, 'Startup7'),
    ('startup', '27/20', '7/5', 8, 'Startup8'),
    ('descent', '6/5', '13/10', 6, 'Descent6'),
    ('descent', '13/10', '27/20', 7, 'Descent7'),
    ('descent', '6/5', '7/5', 8, 'Descent8'),
    ('terminal', '6/5', '7/5', 1, 'Terminal'),
]


def main():
    source = REPO_ROOT/'certificates'/'06_interval_6_5_to_7_5.json'
    certs = json.loads(source.read_text(encoding='utf-8'))
    emitter = PotentialEmitter(OUT, PREFIX, 'export_06_potential.py')
    audit, models = [], {}
    for kind, lo, hi, base, stem in LINKS:
        key = f'{kind},11/6,{lo},{hi},{base}'
        # Match the original rational verifier before the integer conversion.
        rc.replay_potential_link(Q(11, 6), Q(lo), Q(hi), base, kind, certs[key])
        model = export_link(Q(11, 6), Q(lo), Q(hi), base, kind, certs[key])
        models[key] = model
        name = 'cert_06_'+stem.lower()
        audit.append(emitter.emit_link(key, model, stem=stem, name=name))
        print('Exported verified integer tables:', key, flush=True)
    expected_direct = {f'direct,11/6,6/5,7/5,{n}' for n in range(2, 6)}
    rc.require(set(certs) == set(models) | expected_direct, 'unaccounted bundle 06 keys')
    paths = sorted(OUT.glob('*.lean'))
    max_bytes = max(p.stat().st_size for p in paths)
    tools = REPO_ROOT/'lean'/'tools'
    (tools/'potential_06_audit.json').write_text(json.dumps({
        'source': source.name, 'links': audit,
        'max_module_bytes': max_bytes,
    }, indent=2)+'\n', encoding='utf-8')
    cache = REPO_ROOT/'lean'/'.lake'/'potential'
    cache.mkdir(parents=True, exist_ok=True)
    (cache/'potential_06_integer.json').write_text(json.dumps({
        'source': source.name, 'links': models,
    }, indent=2)+'\n', encoding='utf-8')
    print('Modules:', len(paths), 'Maximum bytes:', max_bytes, flush=True)


if __name__ == '__main__':
    main()
