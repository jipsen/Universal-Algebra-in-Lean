"""Independent check by labelled orders and pointwise monotone multiplication."""
from itertools import combinations, permutations, product
from pathlib import Path
import json

def labelled(n):
    X = range(n)
    for cmp in product([-1,0,1],repeat=(max(0,n-2)*max(0,n-3))//2):
        le = {(x,y) for x in X for y in X if x==y or x==0 or y==n-1}
        for (i,j),c in zip(combinations(range(1,n-1),2),cmp):
            if c: le.add((i,j) if c>0 else (j,i))
        if any((i,k) not in le for i,j in le for l,k in le if j==l):
            continue
        principal = {frozenset(i for i in X if (i,j) in le) for j in X}
        if any(a&b not in principal for a in principal for b in principal):
            continue
        # A fixed translation is residuated iff preimages of principal
        # lower sets are principal. No join maps or automorphisms needed.
        def adj(row):
            return all(frozenset(i for i in X if row[i] in d) in principal for d in principal)
        for e in X:
            m = {(x,y):0 for x in X for y in X if not x or not y}
            if n>1 and not e: continue
            for i in X:
                m[i,e] = m[e,i] = i
            cells = [(i,j) for i in X for j in X if (i,j) not in m]
            def search(i):
                if i==len(cells):
                    if not all(adj([m[x,z] for z in X]) and adj([m[z,x] for z in X]) for x in X):
                        return
                    if all(m[m[x,y],z]==m[x,m[y,z]] for x,y,z in product(X,repeat=3)):
                        yield frozenset(le),e,tuple(m[x,y] for x in X for y in X)
                    return
                x,y = cells[i]
                lo = [z for (s,t),z in m.items() if (s,x) in le and (t,y) in le]
                hi = [z for (s,t),z in m.items() if (x,s) in le and (y,t) in le]
                for v in X:
                    if all((w,v) in le for w in lo) and all((v,w) in le for w in hi):
                        m[x,y] = v
                        yield from search(i+1)
                        del m[x,y]
            yield from search(0)

def partitions(n,p=()):
    if len(p)==n:
        yield tuple(p.index(x) for x in p)
    else:
        for i in range(max(p,default=-1)+2):
            yield from partitions(n,p+(i,))

def check(a):
    n = a['size']
    X = range(n)
    v = {o['symbol']:o['values'] for o in a['operations']}
    le = {(x,y) for x in X for y in X if v['meet'][x*n+y]==x}
    for x,y,z in product(X,repeat=3):
        assert ((z,v['meet'][x*n+y]) in le)==((z,x) in le and (z,y) in le)
        assert ((v['join'][x*n+y],z) in le)==((x,z) in le and (y,z) in le)
        assert ((v['mul'][x*n+y],z) in le)==((y,v['ldiv'][x*n+z]) in le)==((x,v['rdiv'][z*n+y]) in le)
    def compatible(p):
        for s,t in v.items():
            if s=='unit': continue
            for x,y,z in product(X,repeat=3):
                if p[x]==p[y] and (p[t[n*x+z]]!=p[t[n*y+z]] or p[t[n*z+x]]!=p[t[n*z+y]]):
                    return False
        return True
    def below(p,q):
        return all(p[x]!=p[y] or q[x]==q[y] for x,y in combinations(X,2))
    con = [p for p in partitions(n) if compatible(p)]
    assert sorted(con)==list(map(tuple,a['congruences']))
    atoms = [p for p in con[:-1] if not any(q!=p and below(q,p) for q in con[:-1])]
    assert a['si']==(len(atoms)==1)
    if a['si']: assert list(atoms[0])==a['monolith']
    orbit = set()
    for p in permutations(X):
        if p[0]!=0 or p[-1]!=n-1: continue
        inv = tuple(p.index(i) for i in X)
        orbit.add((frozenset((p[i],p[j]) for i,j in le),p[v['unit'][0]],
                   tuple(p[v['mul'][n*inv[x]+inv[y]]] for x in X for y in X)))
    return orbit

if __name__=='__main__':
    root = Path(__file__).resolve().parents[2]/'Catalogue'
    rows = json.loads((root/'RL-all.json').read_text())
    assert [a for a in rows if a['si']]==json.loads((root/'RL-si.json').read_text())
    for n in range(1,6):
        seen = set()
        for a in rows:
            if a['size']==n:
                orbit = check(a)
                assert seen.isdisjoint(orbit)
                seen.update(orbit)
        assert seen==set(labelled(n))
        print(n,len(seen),'labelled models with fixed endpoints, all covered exactly once up to isomorphism')
