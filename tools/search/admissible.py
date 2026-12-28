"""Finite free algebras, admissibility and structural completeness."""
import argparse
from itertools import product
import json
from pathlib import Path

from tools.search.finite import Algebra
from tools.search.quasi import homs
from tools.conversion.ua import load, save


def free(gens, limit=256):
    """Generate simultaneous term functions in rank max |A|."""
    if not gens or any(a.sig != gens[0].sig for a in gens):
        raise ValueError('expected a nonempty family of one signature')
    m = max(a.n for a in gens)
    cols = [(a,t) for a in gens for t in product(range(a.n),repeat=m)]
    ids, vectors, terms = {}, [], []

    def insert(v,t):
        if v in ids:
            return
        if len(ids)>=limit:
            raise ValueError('free algebra exceeds limit, computation incomplete')
        ids[v] = len(ids)
        vectors.append(v)
        terms.append(t)

    def apply(i,x):
        return tuple(a.act(i,(vectors[j][col] for j in x))
                     for col,(a,_) in enumerate(cols))

    for j in range(m):
        insert(tuple(t[j] for _,t in cols),j)
    for i,(s,k) in enumerate(gens[0].sig):
        if k==0:
            insert(apply(i,()),[s])
    # Evaluate each tuple when its largest index is first available.
    j = 0
    while j<len(vectors):
        for i,(s,k) in enumerate(gens[0].sig):
            for p in range(k):
                for x in product(*([range(j)]*p+[[j]]+[range(j+1)]*(k-p-1))):
                    insert(apply(i,x),[s]+[terms[z] for z in x])
        j += 1
    n = len(vectors)
    ops = tuple((s,k,tuple(ids[apply(i,x)] for x in product(range(n),repeat=k)))
                for i,(s,k) in enumerate(gens[0].sig))
    return Algebra(n,ops),terms


def compile_term(a,t,n):
    if type(t) is int and t in range(n):
        return lambda rho: rho[t]
    if not isinstance(t,list) or not t or (t[0],len(t)-1) not in a.sig:
        raise ValueError(f'unknown symbol, arity or variable in {t!r}')
    i = a.sig.index((t[0],len(t)-1))
    args = [compile_term(a,z,n) for z in t[1:]]
    return lambda rho: a.act(i,(g(rho) for g in args))


def test_rule(a,c):
    n = c['variables']
    if type(n) is not int or n<0:
        raise ValueError('expected a nonnegative number of variables')
    def equation(eq):
        l,r = (compile_term(a,t,n) for t in eq)
        return lambda rho: l(rho)==r(rho)
    premises = [equation(eq) for eq in c['premises']]
    goal = equation(c['goal'])
    active = False
    for rho in product(range(a.n),repeat=n):
        if all(p(rho) for p in premises):
            active = True
            if not goal(rho):
                return True,rho
    return active,None


def inspect_rule(gens,f,terms,c):
    active,fail = test_rule(f,c)
    counter = None
    for i,a in enumerate(gens):
        _,rho = test_rule(a,c)
        if rho is not None:
            counter = dict(generator=i,assignment=rho)
            break
    return dict(active=active,admissible=fail is None,derivable=counter is None,
                failed_substitution=None if fail is None else [terms[j] for j in fail],
                countermodel=counter)


def sc_obstruction(gens,f):
    """Return a pair no homomorphism to the finite free algebra separates."""
    for i,a in enumerate(gens):
        pairs = {(x,y) for y in range(a.n) for x in range(y)}
        if not pairs:
            continue
        for g in homs(a,f):
            pairs = {(x,y) for x,y in pairs if g[x]==g[y]}
            if not pairs:
                break
        if pairs:
            return dict(generator=i,pair=min(pairs))
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source')
    p.add_argument('rules',type=Path)
    p.add_argument('--export',help='new file for the finite free algebra')
    p.add_argument('--limit',type=int,default=256)
    p.add_argument('--sc',action='store_true')
    args = p.parse_args()
    gens = load(args.source)
    f,terms = free(gens,args.limit)
    out = dict(rank=max(a.n for a in gens),size=f.n,
               rules=[inspect_rule(gens,f,terms,c) for c in json.loads(args.rules.read_text())])
    if args.sc:
        out['obstruction'] = sc_obstruction(gens,f)
        out['structurally_complete'] = out['obstruction'] is None
    if args.export:
        save(args.export,[f])
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
