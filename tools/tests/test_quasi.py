import unittest
from itertools import product
from pathlib import Path
from tools.search.finite import Algebra
from tools.search.quasi import analyse_rel, bounded, homs, order, relative, traces
from tools.tests.test_ua import brute, powerset
from tools.conversion.ua import load


def check_maps(a,b):
    for f in product(range(b.n),repeat=a.n):
        if all(f[y]==b.act(i,(f[z] for z in x)) for i,x,y in a.rows):
            yield f


def brute_traces(tables):
    separated = []
    for a in tables:
        allpairs = {(x,y) for x in range(a.n) for y in range(x)}
        separated.append([allpairs]+[{(x,y) for f in check_maps(a,b) for x,y in allpairs
                                     if f[x]!=f[y]} for b in tables])
    return {frozenset(i for i,(p,*s) in enumerate(separated)
                      if set().union(*(s[j] for j in subset))==p)
            for subset in powerset(len(tables))}


def distributive(rel):
    def join(a,b):
        return frozenset.intersection(*(d for d in rel if a|b<=d))
    return all(a&join(b,c)==join(a&b,a&c) for a,b,c in product(rel,repeat=3))


class QuasiTests(unittest.TestCase):
    def test_pointed(self):
        ds = load((Path(__file__).parents[1] / "examples" / 'pointed.mace4'))
        tables = bounded(ds,4)
        self.assertEqual([a.n for a in tables],[1,2,2,3,3,4,4])
        self.assertEqual(len(traces(tables)),4)
        self.assertCountEqual(traces(tables),brute_traces(tables))
        for a in tables:
            for b in tables:
                self.assertCountEqual(homs(a,b),check_maps(a,b))
            for gens in [ds,ds[:1],ds[1:],[]]:
                expected = []
                for p in brute(a)[1]:
                    q = a.induced(kernel=p)
                    maps = [f for b in gens for f in check_maps(q,b)]
                    if all(any(f[i]!=f[j] for f in maps)
                           for i in range(q.n) for j in range(i)):
                        expected.append(frozenset((j,i) for i in range(a.n)
                                                 for j in range(i) if p[i]==p[j]))
                self.assertCountEqual(relative(a,gens),expected)
                self.assertEqual(analyse_rel(a,gens)['distributive'],distributive(expected))

    def test_majority(self):
        gens = load((Path(__file__).parents[1] / "examples" / 'majority.mace4'))
        tables = bounded(gens,4)
        self.assertEqual(len(tables),11)
        self.assertEqual(len(traces(tables)),7)
        self.assertCountEqual(traces(tables),brute_traces(tables))
        for a in tables:
            rel = relative(a,gens)
            self.assertTrue(distributive(rel))
            self.assertTrue(analyse_rel(a,gens)['member'])

    def test_empty_signature(self):
        gens = [Algebra(2,())]
        ds = bounded(gens,4)
        self.assertEqual([a.n for a in ds],[1,2,3,4])
        self.assertEqual(len(traces(ds)),2)
        info = analyse_rel(ds[2],gens)
        self.assertEqual(len(info['pairs']),5)
        self.assertFalse(info['distributive'])
        self.assertFalse(info['rsi'])
        i,j,k = info['nonprime']
        a,b,c = [set(info['pairs'][x]) for x in (i,j,k)]
        self.assertTrue(b&c<=a and b-a and c-a)


if __name__=='__main__':
    unittest.main()
