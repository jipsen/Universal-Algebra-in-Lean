"""Independent order-four check by enumerating all unital tables with unit 0."""
from itertools import permutations, product
from pathlib import Path
import json
from tools.search.horn_search import Search


def orders():
    for bits in product(range(2), repeat=12):
        it = iter(bits)
        r = tuple(1 if x == y else next(it) for x in range(4) for y in range(4))
        if any(r[4*x+y] and r[4*y+x] for x,y in permutations(range(4),2)):
            continue
        if all(not (r[4*x+y] and r[4*y+z]) or r[4*x+z]
               for x,y,z in permutations(range(4),3)):
            yield r


def canonical(b, r):
    orbit = []
    for perm in permutations((1,2,3)):
        p = (0,) + perm
        orbit.append(tuple(p.index(b[4*x+y]) for x in p for y in p) +
                     tuple(r[4*x+y] for x in p for y in p))
    return min(orbit)


def independent():
    posets = list(orders())
    for rest in product(range(4), repeat=9):
        b = tuple(range(4)) + sum(((x,) + rest[3*x-3:3*x] for x in (1,2,3)), ())
        if any(b[4*b[4*x+y]+z] != b[4*x+b[4*y+z]]
               for x,y,z in product((1,2,3), repeat=3)):
            continue
        for r in posets:
            if all(r[4*b[4*x+z]+b[4*y+z]] and r[4*b[4*z+x]+b[4*z+y]]
                   for x,y in permutations(range(4),2) if r[4*x+y] for z in (1,2,3)):
                yield canonical(b, r)


if __name__ == "__main__":
    theory = json.loads((Path(__file__).parents[1] / "examples" / "horn/pomonoids.json").read_text())
    expected = set(independent())
    found = list(Search(theory, 4).models())
    if (len(expected) != len(found) or any(m[0] != [0] for m in found)
            or {tuple(m[1]+m[2]) for m in found} != expected):
        raise ValueError("The enumeration methods disagree")
    print("Matched all", len(expected), "order-four pomonoid representatives.")
