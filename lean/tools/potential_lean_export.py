"""Shared exact integer-to-Lean export for local potential certificate bundles.

The output checks replay identities, PSD decompositions and the mapping between
the replay remainder and PSD coefficients. Mathematical trajectory semantics are
proved separately in Lean. Every final integer table is rechecked before output.
"""
from math import lcm
from potential_export_core import bareiss_psd_check, rc

def array_text(name, vals, cols=24):
    # Preserve flat-array semantics while avoiding thousands of elaborated zero
    # literals in the sparse interpolation tables.
    rows, pending = [], []
    def flush():
        for i in range(0, len(pending), cols):
            rows.append('  #[' + ', '.join(str(x) for x in pending[i:i+cols]) + ']')
        pending.clear()
    i = 0
    while i < len(vals):
        end = i
        while end < len(vals) and vals[end] == 0:
            end += 1
        if end - i >= 8:
            flush()
            rows.append(f'  Array.replicate {end-i} (0 : ℤ)')
            i = end
        else:
            pending.append(vals[i])
            i += 1
    flush()
    return 'def '+name+' : Array ℤ := Array.flatten #[\n'+',\n'.join(rows)+'\n]\n'


def replay_tables(c):
    dim,nv,nr,deg = c['dim'],c['nv'],len(c['row_names']),c['deg_t']
    atoms = nv+dim*dim
    target,rem,row0,row1,weights = [],[],[],[],[]
    for r in range(nr):
        row0.extend(c['rowF'][r*nv:(r+1)*nv])
        row0.extend(c['rowQ'][2*r*dim*dim:(2*r+1)*dim*dim])
        row1.extend([0]*nv)
        row1.extend(c['rowQ'][(2*r+1)*dim*dim:(2*r+2)*dim*dim])
        for a in range(3):
            for b in range(2):
                weights.append(c['weights'][(2*a+b)*nr+r] if a<=deg else 0)
    for a in range(3):
        for b in range(3):
            vals = (c['targetF'][(3*a+b)*nv:(3*a+b+1)*nv]+
                    c['targetQ'][(3*a+b)*dim*dim:(3*a+b+1)*dim*dim]) if a<=deg else [0]*atoms
            for j,value in enumerate(vals):
                tgt = c['weightScale']*value
                residual = tgt
                for r in range(nr):
                    w0,w1 = weights[(r*3+a)*2:(r*3+a)*2+2]
                    r0,r1 = row0[r*atoms+j],row1[r*atoms+j]
                    residual -= (w0*r0,w0*r1+(w1-w0)*r0,(w1-w0)*r1)[b]
                target.append(tgt)
                rem.append(residual)
    assert len(target)==len(rem)==9*atoms
    return {'target':target,'remainder':rem,'row0':row0,'row1':row1,'weights':weights}


def check_replay_tables(atoms, rows, tables):
    """Mirror Lean checkPotentialReplay AFTER transposing and padding tables."""
    sizes = {'target':9*atoms, 'remainder':9*atoms, 'row0':rows*atoms,
             'row1':rows*atoms, 'weights':6*rows}
    for field,size in sizes.items():
        rc.require(len(tables[field]) == size, 'replay shape: '+field)
    rc.require(all(w >= 0 for w in tables['weights']), 'replay negative weight')
    for a in range(3):
        for b in range(3):
            for j in range(atoms):
                index = (3*a+b)*atoms+j
                value = tables['remainder'][index]
                for r in range(rows):
                    w0,w1 = tables['weights'][(3*r+a)*2:(3*r+a)*2+2]
                    r0,r1 = tables['row0'][r*atoms+j],tables['row1'][r*atoms+j]
                    if b == 0:
                        value += w0*r0
                    elif b == 1:
                        value += w0*r1+(w1-w0)*r0
                    else:
                        value += (w1-w0)*r1
                rc.require(tables['target'][index] == value,
                           f'converted replay residual: {a},{b},{j}')


def check_pstell_tables(n, deg, q, matrices):
    """Mirror Lean checkPstell0/2 on the final common-scale integer arrays."""
    sizes = {'M0':2*n,'Ms':n} if deg == 0 else {
        'M0':4*n,'Mt':2*n,'Ms':2*n,'Mts':n}
    rc.require(len(q) == 9*n*n and set(matrices) == set(sizes), 'PSD tables shape')
    for name,size in sizes.items():
        rc.require(bareiss_psd_check(size,matrices[name]), 'converted Bareiss: '+name)
    for a in range(3):
        for b in range(3):
            for i in range(n):
                for j in range(n):
                    def entry(name,p,r):
                        return matrices[name][(p*n+i)*sizes[name]+r*n+j]
                    m0 = lambda p,r: entry('M0',p,r)
                    ms = lambda p,r: entry('Ms',p,r)
                    if deg == 0:
                        expected = (m0(0,0),m0(0,1)+m0(1,0)+ms(0,0),
                                    m0(1,1)-ms(0,0))[b] if a == 0 else 0
                    else:
                        mt = lambda p,r: entry('Mt',p,r)
                        mts = entry('Mts',0,0)
                        expected = {
                            (0,0):m0(0,0), (2,0):m0(1,1),
                            (0,2):m0(2,2)-ms(0,0), (2,2):m0(3,3)-ms(1,1),
                            (1,0):m0(0,1)+m0(1,0)+mt(0,0),
                            (0,1):m0(0,2)+m0(2,0)+ms(0,0),
                            (2,1):m0(1,3)+m0(3,1)+ms(1,1),
                            (1,2):m0(2,3)+m0(3,2)+mt(1,1)-ms(0,1)-ms(1,0)-mts,
                            (1,1):m0(0,3)+m0(3,0)+m0(1,2)+m0(2,1)+
                                  mt(0,1)+mt(1,0)+ms(0,1)+ms(1,0)+mts,
                        }[a,b]
                    rc.require(q[((3*a+b)*n+i)*n+j] == expected,
                               f'converted PSD residual: {a},{b},{i},{j}')


class PotentialEmitter:
    def __init__(self, out, prefix, generator):
        self.out = out
        self.prefix = prefix
        self.header = f'/-! Generated by lean/tools/{generator}. Do not edit by hand. -/\n'
        self.out.mkdir(parents=True, exist_ok=True)

    def write_module(self, stem, imports, body):
        text = '\n'.join('import '+i for i in imports)+'\n\n'+self.header+(
            '\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n'
            '\nnamespace DrsConjecture\n\n')+body+'\nend DrsConjecture\n'
        data = text.encode('utf-8')
        if len(data)>150000:
            raise ValueError(f'{stem} exceeds 150 KB: {len(data)}')
        (self.out/(stem+'.lean')).write_bytes(data)


    def emit_array(self, stem, name, vals, cols=24, *, decimal_rows=False):
        # Split on full rows, so every generated module stays below 150 KB.
        chunks, chunk, length = [], [], 0
        for i in range(0,len(vals),cols):
            row = vals[i:i+cols]
            rowlen = sum(len(str(x))+2 for x in row)+8
            if length+rowlen>115000 and chunk:
                chunks.append(chunk)
                chunk, length = [], 0
            chunk.extend(row)
            length += rowlen
        chunks.append(chunk)
        def write_part(part, declaration, values):
            if decimal_rows:
                rows = ['  parseIntArray "' + ' '.join(map(str, values[i:i+cols])) + '"'
                        for i in range(0, len(values), cols)]
                body = 'def ' + declaration + ' : Array ℤ := Array.flatten #[\n' + ',\n'.join(rows) + '\n]\n'
                self.write_module(part, ['DrsConjecture.IntArray'], body)
            else:
                self.write_module(part, ['Mathlib.Data.Int.Init'], array_text(declaration, values, cols))

        if len(chunks)==1:
            write_part(stem, name, vals)
        else:
            parts = []
            for i, chunk in enumerate(chunks):
                part = stem+f'_Part{i}'
                parts.append(part)
                write_part(part, name+f'_part{i}', chunk)
            self.write_module(stem,[self.prefix+p for p in parts],
                         'def '+name+' : Array ℤ := Array.flatten #['+
                         ', '.join(name+f'_part{i}' for i in range(len(parts)))+']\n')
        return self.prefix+stem


    def emit_link(self, key, c, *, stem, name):
        tables = replay_tables(c)
        check_replay_tables(c['nv']+c['dim']**2,len(c['row_names']),tables)
        imports=[]
        for field,vals in tables.items():
            imports.append(self.emit_array(stem+'_'+field,name+'_'+field,vals))
        self.write_module(stem+'_Replay',['DrsConjecture.PotentialEngine',*imports],
            f'def {name}_replay : PotentialReplayData where\n'
            f'  atoms := {c["nv"]+c["dim"]**2}\n  rows := {len(c["row_names"])}\n'+
            ''.join(f'  {f} := {name}_{f}\n' for f in tables)+
            f'\ntheorem {name}_replay_ok : checkPotentialReplay {name}_replay = true := by native_decide\n')
        ms=lcm(*(m['scale'] for m in c['matrices'].values()))
        sw=c['scale']*c['weightScale']
        atoms=c['nv']+c['dim']**2
        q=[x*ms for ab in range(9) for x in tables['remainder'][ab*atoms+c['nv']:(ab+1)*atoms]]
        rc.require(all(tables['remainder'][ab*atoms+j] == 0
                       for ab in range(9) for j in range(c['nv'])),
                   'remainder function-value terms are not zero')
        matrices={bn:[x*(ms//m['scale'])*sw for x in m['values']] for bn,m in c['matrices'].items()}
        check_pstell_tables(c['dim'],c['deg_t'],q,matrices)
        imports=[self.emit_array(stem+'_Q',name+'_Q',q,c['dim'])]
        for field,vals in matrices.items():
            imports.append(self.emit_array(stem+'_'+field,name+'_'+field,vals,c['matrices'][field]['size']))
        self.write_module(stem+'_Psd',['DrsConjecture.PotentialPsd',*imports],
            f'def {name}_psd : IntegerPstellData where\n  n := {c["dim"]}\n  Q := {name}_Q\n'+
            ''.join(f'  {f} := '+(name+'_'+f if f in matrices else '#[]')+'\n' for f in ('M0','Mt','Ms','Mts'))+
            f'\ntheorem {name}_psd_ok : checkPstell{c["deg_t"]} {name}_psd = true := by native_decide\n')
        self.emit_remainder(stem, name, c, ms)
        return {'key':key,'kind':c['kind'],'base':c['base'],'rho':c['rho'],
                'lo':c['lo'],'hi':c['hi'],'nv':c['nv'],'stem':stem,'name':name,'dim':c['dim'],'rows':len(c['row_names']),
                'coefficient_scale':c['scale'],'weight_scale':c['weightScale'],
                'psd_common_scale':ms,'psd_remainder_scale':ms*sw}

    def emit_remainder(self, stem, name, c, scale):
        n, nv = c['dim'], c['nv']
        self.write_module(stem+'Remainder', ['DrsConjecture.PotentialAtoms',
            self.prefix+stem+'_Psd', self.prefix+stem+'_remainder'], f'''
def {name}_remainder_scale : ℤ := {scale}

theorem {name}_remainder_ok :
    checkPotentialRemainder {nv} {name}_remainder {name}_psd
      {name}_remainder_scale = true := by native_decide

theorem {name}_remainder_scale_pos :
    (0 : ℝ) < ({name}_remainder_scale : ℝ) := by
  norm_num [{name}_remainder_scale]

theorem {name}_remainder_gram
    {{H : Type*}} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fv : Fin {nv} → ℝ) (u : Fin {n} → H) (a b : Fin 3) :
    ({name}_remainder_scale : ℝ) *
      potentialDot {name}_remainder ((a.val * 3 + b.val) * {nv+n*n})
        (potentialAtoms fv u) =
      gramQuad (fun i j : Fin {n} =>
        (pstellQEntry {name}_psd a.val b.val i.val j.val : ℝ)) u :=
  checkPotentialRemainder_sound {nv} {name}_remainder {name}_psd
    {name}_remainder_scale {name}_remainder_ok fv u a b
''')

