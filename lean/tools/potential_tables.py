"""Integer replay and positivity tables in Lean array order."""
from potential_export_core import bareiss_psd_check, rc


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
