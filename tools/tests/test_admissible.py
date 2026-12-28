import json
from itertools import product
from pathlib import Path
import unittest

from tools.search.admissible import compile_term,free,inspect_rule,sc_obstruction
from tools.search.finite import Algebra
from tools.conversion.ua import load


class TestFree(unittest.TestCase):
    def test_pointed(self):
        path = Path(__file__).parents[1] / "examples"
        gens = load(path/'pointed.mace4')
        rules = json.loads((path/'pointed-rules.json').read_text())
        f,terms = free(gens)
        self.assertEqual(f.n,4)
        rows = [inspect_rule(gens,f,terms,c) for c in rules]
        self.assertEqual([(r['active'],r['admissible'],r['derivable']) for r in rows],
                         [(False,True,False),(True,True,True),(True,False,False)])
        self.assertEqual(rows[2]['failed_substitution'],[0,1])
        self.assertEqual(sc_obstruction(gens,f),dict(generator=1,pair=(0,1)))
        self.assertIsNone(sc_obstruction(gens[:1],free(gens[:1])[0]))

    def test_sets(self):
        gens = [Algebra(3,())]
        f,terms = free(gens)
        self.assertEqual(terms,[0,1,2])
        self.assertIsNone(sc_obstruction(gens,f))

    def test_binary_tables(self):
        for v in product(range(2),repeat=4):
            a = Algebra(2,(('m',2,v),))
            f,ts = free([a])
            # All representatives have different truth tables. For every
            # assignment their evaluation is a homomorphism back to a.
            cols = [tuple(compile_term(a,t,2)(rho) for t in ts)
                    for rho in product(range(2),repeat=2)]
            self.assertEqual(len(set(zip(*cols))),f.n)
            for col in cols:
                for i,x,y in f.rows:
                    self.assertEqual(col[y],a.act(i,[col[j] for j in x]))

    def test_stop(self):
        with self.assertRaises(ValueError):
            free([Algebra(2,())],limit=1)
        with self.assertRaises(ValueError):
            compile_term(Algebra(2,()),2,2)


if __name__=='__main__':
    unittest.main()
