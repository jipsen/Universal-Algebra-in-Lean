import itertools as it
import random
import subprocess
import tempfile
import unittest
from pathlib import Path
from tools.conversion import ua
from tools.search.finite import Algebra, catalogue, covers, downsets, onto


def binary(n,v):
    return Algebra(n,(('*',2,tuple(v)),))


def powerset(n):
    return [frozenset(i for i in range(n) if b >> i & 1) for b in range(1<<n)]


def brute(a):
    n = a.n
    subsets = [s for s in powerset(n) if all(y in s or not set(x)<=s for _,x,y in a.rows)]
    kernels = set()
    for f in it.product(range(n),repeat=n):
        p = tuple(f.index(i) for i in f)
        if all(p[y]==p[z] for i,x,y in a.rows for j,t,z in a.rows
               if i==j and list(map(p.__getitem__,x))==list(map(p.__getitem__,t))):
            kernels.add(p)
    return subsets,kernels


def maps(a,b):
    for f in it.product(range(b.n),repeat=a.n):
        if len(set(f))==b.n and all(f[y]==b.act(i,map(f.__getitem__,x)) for i,x,y in a.rows):
            yield f


class Tests(unittest.TestCase):
    def test_closures(self):
        rng = random.Random(17)
        algebras = [binary(2,v) for v in it.product(range(2),repeat=4)]
        for n in (1,3,4):
            algebras += [binary(n,rng.choices(range(n),k=n*n)) for _ in range(8)]
        algebras += [Algebra(4,()),Algebra(3,(('c',0,(1,)),('f',1,(0,0,1))))]
        for a in algebras:
            sets,kernels = brute(a)
            self.assertCountEqual(a.subsets(),filter(bool,sets))
            self.assertCountEqual(a.congruences(),kernels)
            for s in powerset(a.n):
                self.assertEqual(a.closure(s),min((t for t in sets if s<=t),key=len))
            for x,y in it.combinations(range(a.n),2):
                self.assertEqual(a.cg([(x,y)]),max((p for p in kernels if p[x]==p[y]),
                                                   key=lambda p:len(set(p))))
            self.assertEqual(a.si(),any(all(p[x]==p[y] for p in kernels if len(set(p))<a.n)
                                        for x,y in it.combinations(range(a.n),2)))

    def test_maps(self):
        algebras = [binary(2,v) for v in it.product(range(2),repeat=4)]
        algebras += [binary(n,it.starmap(min,it.product(range(n),repeat=2))) for n in (1,3,4)]
        for a,b in it.product(algebras,repeat=2):
            found = onto(a,b)
            expected = set(maps(a,b))
            self.assertTrue(found in expected if expected else found is None)
            self.assertEqual(onto(a,b,True) is not None, bool(expected) and a.n==b.n)

    def test_previous_example(self):
        def d(n,f):
            m = tuple(y if y==z else x for x,y,z in it.product(range(n),repeat=3))
            return Algebra(n,(('m',3,m),('u',1,f)))
        reps,lo = catalogue([d(3,(0,1,2)),d(2,(1,0))])
        self.assertEqual([a.n for a in reps],[2,2,3])
        self.assertEqual(list(covers(lo)),[(0,2)])
        self.assertEqual(len(list(downsets(lo))),6)

    def test_orders(self):
        for mask in range(64):
            lo = [{i} for i in range(4)]
            for k,(i,j) in enumerate(it.combinations(range(4),2)):
                if mask >> k & 1:
                    lo[j] |= lo[i]
            ideals = list(downsets(lo))
            inc = [{j for j,(_,e) in enumerate(ideals) if e<=d} for _,d in ideals]
            self.assertCountEqual(ua.ideal_covers(ideals),covers(inc))
            self.assertCountEqual([d for _,d in ideals],
                                  [s for s in powerset(4) if all(lo[i]<=s for i in s)])

    def test_formats(self):
        a, = ua.load((Path(__file__).parents[1] / "examples" / 'example.mace4'))
        a = Algebra(a.n,a.ops+(('t',3,tuple(i//9 for i in range(27))),))
        with tempfile.TemporaryDirectory() as tmp:
            for ext in ('ua','json','portable','db','mace4','prover9'):
                path = Path(tmp)/('a.'+ext)
                ds = [a] if ext=='ua' else [a,a]
                ua.save(path,ds)
                self.assertEqual(ua.load(path),ds)
            for i,d in enumerate([a,Algebra(2,()),Algebra(2,(('a"β',0,(1,)),))]):
                path = Path(tmp)/'Imported.lean'
                dst = Path(tmp)/'result.json'
                path.write_text(ua.lean([d])+
                    '\ndef main (args : List String) : IO Unit := UniversalAlgebra.Search.Table.writeJSON (args.headD "") Imported.tables Imported.names\n')
                subprocess.run(['lake','env','lean','--run',str(path),str(dst)],check=True)
                self.assertEqual(ua.load(dst),[d])

    def test_reject(self):
        for row in ('relation(p(_),[0,1])','function(f(_),[0,-1])','function(f(_),[0])',
                    'function(c,[0]),function(c,[1])'):
            with self.assertRaises(ValueError):
                list(ua.mace('interpretation(2, [], ['+row+']).'))


if __name__ == '__main__':
    unittest.main()
