"""Finite nonempty algebras on range(n). Last coordinate varies fastest."""
from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations, product
from functools import cached_property


@dataclass(frozen=True)
class Algebra:
    n: int
    ops: tuple  # sorted (symbol, arity, tuple of outputs)

    def __post_init__(self):
        if type(self.n) is not int or self.n < 1:
            raise ValueError("expected positive size")
        for s, k, v in self.ops:
            if not isinstance(s, str) or not s.strip() or type(k) is not int or k < 0:
                raise ValueError("invalid operation symbol or arity")
            if (self.n > 1 and k > len(v).bit_length()) or len(v) != self.n**k:
                raise ValueError("incorrect table length")
            if any(type(x) is not int or x not in range(self.n) for x in v):
                raise ValueError("partial or out-of-range table")
        object.__setattr__(self, 'ops', tuple(sorted(self.ops)))
        if len(set(self.sig)) != len(self.ops):
            raise ValueError("duplicate operation")

    @property
    def sig(self):
        return tuple((s, k) for s, k, v in self.ops)

    @cached_property
    def rows(self):
        return tuple((i, x, y) for i, (_, k, v) in enumerate(self.ops)
                     for x, y in zip(product(range(self.n), repeat=k), v))

    def act(self, i, x):
        j = 0
        for a in x:
            j = j*self.n+a
        return self.ops[i][2][j]

    def closure(self, seeds=()):
        # Evaluate each tuple once, when its last new element is added.
        seen = set(seeds)
        if not seen <= set(range(self.n)):
            raise ValueError("bad generator")
        seen.update(v[0] for _, k, v in self.ops if k == 0)
        todo, old = deque(sorted(seen)), []
        while todo:
            a = todo.popleft()
            current = old+[a]
            for i, (_, k, _) in enumerate(self.ops):
                for j in range(k):
                    for x in product(*([old]*j + [[a]] + [current]*(k-j-1))):
                        y = self.act(i, x)
                        if y not in seen:
                            todo.append(y)
                            seen.add(y)
            old = current
        return frozenset(seen)

    def subsets(self):
        yield from (s for s in closed_sets(range(self.n), self.closure) if s)

    def cg(self, pairs):
        parent = list(range(self.n))
        def find(x):
            while x != parent[x]:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            a, b = find(a), find(b)
            parent[max(a, b)] = min(a, b)
            return a != b

        for a, b in pairs:
            if a not in range(self.n) or b not in range(self.n):
                raise ValueError("bad pair")
            union(a, b)
        # Refine row keys after merging output blocks until stable.
        while True:
            first, changed = {}, False
            for i, x, y in self.rows:
                key = i, tuple(map(find, x))
                changed |= union(y, first.setdefault(key, y))
            if not changed:
                return tuple(map(find, range(self.n)))

    def congruences(self):
        pairs = list(combinations(range(self.n), 2))
        def close(seed):
            p = self.cg(seed)
            return frozenset((x,y) for x,y in pairs if p[x] == p[y])
        for r in closed_sets(pairs, close):
            yield self.cg(r)

    def induced(self, subset=None, kernel=None):
        reps = sorted(set(kernel) if kernel is not None else subset)
        labels = {a: j for j, a in enumerate(reps)}
        def out(i, x):
            y = self.act(i, x)
            return labels[kernel[y] if kernel is not None else y]
        return Algebra(len(reps), tuple((s,k,tuple(out(i,x) for x in product(reps,repeat=k)))
                                        for i,(s,k,_) in enumerate(self.ops)))

    def si(self):
        # Meet of principal nonzero congruences.
        pairs = list(combinations(range(self.n), 2))
        common = set(pairs)
        for pair in pairs:
            p = self.cg([pair])
            common = {(x,y) for x,y in common if p[x] == p[y]}
            if not common:
                return False
        return bool(common)


def closed_sets(universe, close):
    """NextClosure in lectic order, storing only the current closed set."""
    u = list(universe)
    a = close([])
    while True:
        yield a
        prefix = set(a)
        for i in reversed(range(len(u))):
            if u[i] in prefix:
                prefix.remove(u[i])
            else:
                b = close(prefix | {u[i]})
                if all(x in prefix for x in u[:i] if x in b):
                    a = b
                    break
        else:
            return


def colours(a, b):
    """Joint colour refinement on position-labelled operation incidences."""
    ca = cb = [0]*a.n
    while True:
        ids = {}
        def refine(d, c):
            bags = [[] for _ in c]
            for i, x, y in d.rows:
                t = x+(y,)
                key = tuple(c[z] for z in t)
                for j,z in enumerate(t):
                    bags[z].append((i,j,key))
            return [ids.setdefault((v,tuple(sorted(bag))), len(ids))
                    for v,bag in zip(c,bags)]
        na, nb = refine(a,ca), refine(b,cb)
        if Counter(na) != Counter(nb):
            return None
        if len(ids) == len(set(ca)):
            return na,nb
        ca,cb = na,nb


def onto(a, b, iso=False):
    """Return a surjective homomorphism as an image tuple, or None."""
    if a.sig != b.sig or a.n < b.n or (iso and a.n != b.n):
        return None
    cs = colours(a,b) if a.n == b.n else ([0]*a.n,[0]*b.n)
    if cs is None:
        return None
    ca, cb = cs
    domains = [[j for j,c in enumerate(cb) if c == v] for v in ca]
    incident = [[] for _ in ca]
    const = []
    for row in a.rows:
        i,x,y = row
        if not x:
            const.append((y,b.act(i,x)))
        for z in set(x):
            incident[z].append(row)

    def search(f, todo):
        used = set(f.values())
        while todo:
            z,v = todo.pop()
            if z in f:
                if f[z] != v:
                    return None
                continue
            if ca[z] != cb[v]:
                return None
            f[z] = v
            used.add(v)
            if len(used)+a.n-len(f) < b.n:
                return None
            for i,x,y in incident[z]:
                if all(t in f for t in x):
                    todo.append((y,b.act(i,map(f.get,x))))
        if len(f) == a.n:
            return tuple(f[z] for z in range(a.n))
        z = min((z for z in range(a.n) if z not in f),
                key=lambda z:(len(domains[z]),-len(incident[z])))
        for v in domains[z]:
            if v in used and len(used)+a.n-len(f) == b.n:
                continue
            g = search(f.copy(),[(z,v)])
            if g is not None:
                return g
    return search({},const)


def catalogue(gens):
    """SI representatives in HS(gens) and the bottom-to-top HS order."""
    if not gens or any(a.sig != gens[0].sig for a in gens):
        raise ValueError("expected generators of a common signature")
    reps = []
    for a in gens:
        for s in a.subsets():
            d = a.induced(s)
            for p in d.congruences():
                q = d.induced(kernel=p)
                if q.si() and not any(onto(q,b,True) for b in reps):
                    reps.append(q)
    reps.sort(key=lambda a:a.n)
    order = [{j} for j in range(len(reps))]
    for j,a in enumerate(reps):
        for s in a.subsets():
            d = a.induced(s)
            for i,b in enumerate(reps[:j]):
                if i not in order[j] and onto(d,b):
                    order[j].add(i)
    return reps, order


def covers(lower):
    for j, below in enumerate(lower):
        strict = below-{j}
        for i in sorted(strict):
            if not any(i in lower[k] for k in strict-{i}):
                yield i,j


def downsets(lower):
    """Each downset appears once, indexed by its maximal antichain."""
    def visit(rest, maximal, ideal):
        yield maximal, ideal
        while rest:
            i, *rest = rest
            yield from visit([j for j in rest if i not in lower[j] and j not in lower[i]],
                             maximal+[i], ideal|lower[i])
    yield from visit(list(range(len(lower))), [], set())


def ideal_covers(ideals):
    # Removing one maximal element gives exactly the immediate predecessors.
    index = {frozenset(d):i for i,(_,d) in enumerate(ideals)}
    for j,(maximal,d) in enumerate(ideals):
        for x in maximal:
            yield index[frozenset(d-{x})], j


def dot(edges, labels):
    lines = ['digraph Hasse {','  rankdir=BT;']
    lines += [f'  v{i} [label="{s}"];' for i,s in enumerate(labels)]
    lines += [f'  v{i} -> v{j};' for i,j in edges]
    return '\n'.join(lines+['}'])+'\n'
