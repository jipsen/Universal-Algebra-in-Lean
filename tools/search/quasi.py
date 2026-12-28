"""Bounded subquasivariety computations on total nonempty finite tables."""
import argparse
import json
from itertools import combinations, product
from pathlib import Path
from tools.search.finite import Algebra, closed_sets, covers, dot, onto
from tools.conversion.ua import load, save


def direct(a,b):
    if a.sig != b.sig:
        raise ValueError('different signatures')
    def output(i,t):
        x = a.act(i,(z//b.n for z in t))
        y = b.act(i,(z%b.n for z in t))
        return x*b.n+y
    return Algebra(a.n*b.n,tuple((s,k,tuple(output(i,t) for t in
        product(range(a.n*b.n),repeat=k))) for i,(s,k) in enumerate(a.sig)))


def small_subsets(a,bound):
    seen = set()
    todo = [a.closure()]
    while todo:
        s = todo.pop()
        if len(s)>bound or s in seen:
            continue
        seen.add(s)
        if s:
            yield s
        if len(s)<bound:
            for x in range(a.n):
                if x not in s:
                    todo.append(a.closure(s|{x}))


def bounded(gens,bound):
    """All members of Q(gens) of sizes 1..bound up to isomorphism.

    Build images of successive finite projections. The first image is
    trivial, every next one is a subalgebra of previous image x generator.
    No intermediate image of a size-bounded algebra can exceed the bound.
    """
    if bound<1 or not gens or any(a.sig!=gens[0].sig for a in gens):
        raise ValueError('positive bound and nonempty common-signature family required')
    reps = [Algebra(1,tuple((s,k,(0,)) for s,k in gens[0].sig))]
    for a in reps:  # list grows during traversal
        for g in gens:
            d = direct(a,g)
            for s in small_subsets(d,bound):
                if len(s)<=a.n or len({x//g.n for x in s})!=a.n:
                    continue
                q = d.induced(s)
                if not any(onto(q,b,True) for b in reps if b.n==q.n):
                    reps.append(q)
    return sorted(reps,key=lambda a:a.n)


def homs(a,b):
    """Propagate forced outputs. Repeated images are permitted."""
    if a.sig!=b.sig:
        raise ValueError('different signatures')
    incident = [[] for _ in range(a.n)]
    constants = []
    for i,x,y in a.rows:
        if not x:
            constants.append((y,b.act(i,x)))
        for z in set(x):
            incident[z].append((i,x,y))

    def visit(f,todo):
        while todo:
            z,v = todo.pop()
            if z in f:
                if f[z]!=v:
                    return
                continue
            f[z] = v
            for i,x,y in incident[z]:
                if all(j in f for j in x):
                    todo.append((y,b.act(i,map(f.get,x))))
        if len(f)==a.n:
            yield tuple(f[i] for i in range(a.n))
            return
        z = max((i for i in range(a.n) if i not in f),key=lambda i:len(incident[i]))
        for v in range(b.n):
            yield from visit(f.copy(),[(z,v)])
    yield from visit({},constants)


def kernels(a,b):
    pairs = list(combinations(range(a.n),2))
    return {frozenset((i,j) for i,j in pairs if f[i]==f[j]) for f in homs(a,b)}


def relative(a,gens):
    """All intersections of hom kernels, including the universal relation."""
    rel = {frozenset(combinations(range(a.n),2))}
    for b in gens:
        for k in kernels(a,b):
            rel |= {r & k for r in rel}
    return sorted(rel,key=lambda r:(len(r),sorted(r)))


def order(sets):
    return [{i for i,x in enumerate(sets) if x<=y} for y in sets]


def analyse_rel(a,gens):
    rel = relative(a,gens)
    lower = order(rel)
    edges = list(covers(lower))
    cmi = [i for i in range(len(rel)) if sum(j==i for j,_ in edges)==1]
    witness = next(([i,j,k] for i in cmi for j,k in combinations(range(len(rel)),2)
                    if j not in lower[i] and k not in lower[i]
                    and rel[j]&rel[k]<=rel[i]),None)
    return dict(pairs=[sorted(r) for r in rel],covers=edges,cmi=cmi,
                member=not rel[0],rsi=not rel[0] and 0 in cmi,
                distributive=witness is None,nonprime=witness)


def traces(tables):
    # sep[i][j] lists pairs of i separated by some homomorphism into j.
    pairs = [frozenset(combinations(range(a.n),2)) for a in tables]
    sep = [[p-p.intersection(*kernels(a,b)) for b in tables] for a,p in zip(tables,pairs)]
    def close(seed):
        return frozenset(i for i,p in enumerate(pairs)
                         if not p.difference(*(sep[i][j] for j in seed)))
    return list(closed_sets(range(len(tables)),close))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source')
    p.add_argument('directory',type=Path)
    p.add_argument('--bound',type=int,required=True)
    args = p.parse_args()
    gens = load(args.source)
    tables = bounded(gens,args.bound)
    masks = traces(tables)
    edges = list(covers(order(masks)))
    info = [analyse_rel(a,gens) for a in tables]
    root = args.directory
    root.mkdir()
    save(root/'catalogue.json',tables)
    (root/'relative.json').write_text(json.dumps(info,indent=2))
    (root/'traces.json').write_text(json.dumps(dict(bound=args.bound,
        masks=[sorted(m) for m in masks],covers=edges),indent=2))
    (root/'traces.dot').write_text(dot(edges,[str(sorted(m)) for m in masks]))
    for i,r in enumerate(info):
        (root/f'con{i}.dot').write_text(dot(r['covers'],[str(j) for j in range(len(r['pairs']))]))
    print(len(tables),'tables,',len(masks),'traces,',
          sum(not r['distributive'] for r in info),'nondistributive relative lattices')


if __name__=='__main__':
    main()
