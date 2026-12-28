"""Finite mixed Horn search. Input is the JSON produced by Finite.exportTheory."""
from itertools import product, permutations
from pathlib import Path
import argparse
import json


class Search:
    def __init__(self, theory, n, symmetry=True):
        self.n = n
        if n < 0:
            raise ValueError("negative size")
        self.fun = len(theory["functions"])
        self.arities = theory["functions"] + theory["relations"]
        self.cells, self.blocks, self.index = [], [], {}
        self.nodes = self.forced = self.pruned = 0
        for s, k in enumerate(self.arities):
            start = len(self.cells)
            for t in product(range(n), repeat=k):
                self.index[s, t] = len(self.cells)
                self.cells.append((s, t))
            self.blocks.append(slice(start, len(self.cells)))
        self.actions = []
        # Read the renamed table at target position t from source position p(t).
        if symmetry:
            for p in permutations(range(n)):
                if p == tuple(range(n)):
                    continue
                inv = tuple(p.index(j) for j in range(n))
                self.actions.append((inv, [self.index[s, tuple(p[x] for x in t)]
                                           for s, t in self.cells]))

        def ground(t, env, atom=False):
            if type(t) is int:
                if atom or not 0 <= t < len(env):
                    raise ValueError("bad variable")
                return env[t]
            sym, *args = t
            if sym == "=":
                if not atom or len(args) != 2:
                    raise ValueError("bad equality")
            elif (type(sym) is not int or not 0 <= sym < len(self.arities) or
                  atom != (sym >= self.fun) or len(args) != self.arities[sym]):
                raise ValueError("bad symbol or arity")
            return (sym, tuple(ground(a, env) for a in args))

        self.rules = []
        for k, pre, goal in theory["rules"]:
            for env in product(range(n), repeat=k):
                self.rules.append([(ground(a, env, True), False) for a in pre] +
                                  ([] if goal is None else [(ground(goal, env, True), True)]))
        self.rules.sort(key=len)

    def canonical(self, data):
        for inv, perm in self.actions:
            for i, j in enumerate(perm):
                a, b = data[i], data[j]
                # Never skip an unresolved earlier comparison.
                if a is None or b is None:
                    break
                if self.cells[i][0] < self.fun:
                    b = inv[b]
                if a > b:
                    return False
                if a < b:
                    break
        return True

    def term(self, t, data):
        # An unresolved cell has a negative code. None means unknown address.
        if type(t) is int:
            return t
        s, args = t
        row = tuple(self.term(a, data) for a in args)
        if any(v is None or v < 0 for v in row):
            return None
        i = self.index[s, row]
        return data[i] if data[i] is not None else -1-i

    def literal(self, atom, positive, data):
        s, args = atom
        if s != "=":
            v = self.term(atom, data)
            if v is None:
                return None
            return (v == positive) if v >= 0 else (-1-v, int(positive))
        a, b = (self.term(t, data) for t in args)
        if a is None or b is None:
            return None
        if a == b:
            return positive
        if min(a, b) >= 0:
            return not positive
        if positive and max(a, b) >= 0:
            return (-1-min(a, b), max(a, b))
        return None

    def propagate(self, data):
        changed = True
        while changed:
            changed = False
            for rule in self.rules:
                pending = False
                for atom, sign in rule:
                    r = self.literal(atom, sign, data)
                    if r is True or r is None:
                        break
                    if r is not False:
                        if pending is not False:
                            break
                        pending = r
                else:
                    if pending is False:
                        return False
                    i, v = pending
                    data[i] = v
                    self.forced += 1
                    changed = True
        return True

    def visit(self, data):
        self.nodes += 1
        if not self.propagate(data):
            return
        if not self.canonical(data):
            self.pruned += 1
            return
        if None not in data:
            yield [data[b] for b in self.blocks]
            return
        i = data.index(None)
        for v in range(self.n if self.cells[i][0] < self.fun else 2):
            child = data.copy()
            child[i] = v
            yield from self.visit(child)

    def models(self):
        if not self.n and 0 in self.arities[:self.fun]:
            return
        yield from self.visit([None]*len(self.cells))


def lean_checks(name, n, rows):
    if not n:
        raise ValueError("Lean replay uses positive sizes")
    alpha, cls, count = {"graphs": ("graph", "Graph", 0),
                         "pomonoids": ("pom", "Pomonoid", 2)}[name]
    def arrays(tables, relation):
        def item(x):
            return str(bool(x)).lower() if relation else str(x)
        return "#[" + ",".join("#[" + ",".join(map(item, t)) + "]" for t in tables) + "]"
    yield "import Tests.Horn.Horn\nimport UniversalAlgebra.Finite.HornExport\nopen UniversalAlgebra.Horn UniversalAlgebra.Horn.Finite"
    for i, row in enumerate(rows):
        yield (f"def candidate{i} := readTable Tests.Horn.{alpha} {n-1} "
               f"{arrays(row[:count], False)} {arrays(row[count:], True)}")
        yield (f"example : (spec {cls}.laws {cls}.denials).Models candidate{i}.obj := by\n"
               f"  exact @of_decide_eq_true _ (modelTest candidate{i} {cls}.laws {cls}.denials) rfl")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("theory", type=Path)
    p.add_argument("n", type=int)
    p.add_argument("--labelled", action="store_true")
    p.add_argument("--lean", type=Path, help="emit proofs for bundled graphs or pomonoids")
    args = p.parse_args()
    s = Search(json.loads(args.theory.read_text()), args.n, not args.labelled)
    models = list(s.models())
    if args.lean:
        args.lean.write_text("\n".join(lean_checks(args.theory.stem, args.n, models))+"\n")
    print(json.dumps(dict(size=args.n, count=len(models), nodes=s.nodes, forced=s.forced,
                          symmetry_pruned=s.pruned, models=models)))
