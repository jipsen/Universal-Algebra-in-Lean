from itertools import permutations, product
from pathlib import Path
import json
import unittest
from tools.search.horn_search import Search


def load(name):
    return json.loads((Path(__file__).parents[1] / "examples" / "horn" / (name+".json")).read_text())


def brute_three():
    """Independent enumeration of all three-element ordered monoids."""
    v = range(3)
    pairs = list(product(v, repeat=2))
    triples = list(product(v, repeat=3))
    orders = []
    for a in product((0, 1), repeat=9):
        le = lambda x, y: a[x*3+y]
        if (all(le(x,x) for x in v)
                and all(x == y or not (le(x,y) and le(y,x)) for x,y in pairs)
                and all(not (le(x,y) and le(y,z)) or le(x,z) for x,y,z in triples)):
            orders.append(a)
    for b in product(v, repeat=9):
        mul = lambda x, y: b[3*x+y]
        for e in v:
            if not all(mul(x,e) == mul(e,x) == x for x in v):
                continue
            if not all(mul(mul(x,y),z) == mul(x,mul(y,z)) for x,y,z in triples):
                continue
            for a in orders:
                le = lambda x, y: a[x*3+y]
                if all(not le(x,y) or (le(mul(x,z),mul(y,z)) and le(mul(z,x),mul(z,y)))
                       for x,y,z in triples):
                    yield (e,)+b+a


def orbit(t):
    for p in permutations(range(3)):
        v = tuple(p.index(x) for x in range(3))
        yield ((p[t[0]],) + tuple(p[t[1+3*x+y]] for x in v for y in v)
               + tuple(t[10+3*x+y] for x in v for y in v))


class HornSearch(unittest.TestCase):
    def test_graphs(self):
        for n, count in enumerate([1,1,2,4,11,34]):
            self.assertEqual(len(list(Search(load("graphs"), n).models())), count)
        self.assertEqual(len(list(Search(load("graphs"), 4, False).models())), 64)

    def test_ordered_monoids(self):
        all3 = set(brute_three())
        canonical = {min(orbit(t)) for t in all3}
        self.assertEqual((len(all3),len(canonical)), (213,37))
        for symmetry,expected in [(True,canonical),(False,all3)]:
            results = [tuple(sum(m,[])) for m in Search(load("pomonoids"),3,symmetry).models()]
            self.assertEqual(set(results),expected)
            self.assertEqual(len(results),len(expected))
        self.assertEqual(list(Search(load("pomonoids"),0).models()),[])

    def test_nullary(self):
        law = dict(functions=[], relations=[0], rules=[[0,[[0]],None]])
        self.assertEqual(list(Search(law,0).models()),[[[0]]])
        law["rules"].append([0,[],[0]])
        self.assertEqual(list(Search(law,1).models()),[])

    def test_equality_premise(self):
        t = dict(functions=[1], relations=[], rules=[[1,[["=",[0,0],0]],None]])
        self.assertEqual(len(list(Search(t,3,False).models())),8)
