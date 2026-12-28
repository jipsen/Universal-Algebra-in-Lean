"""Enumerate unital, possibly noncommutative and nonintegral residuated lattices."""
from itertools import product, permutations, combinations
from collections import Counter
from pathlib import Path
import json
from tools.search.finite import Algebra
from tools.conversion.ua import record

def lattices(n):
    # Number a linear extension with bottom 0 and top n-1.
    X = range(n)
    pairs = list(combinations(range(1,n-1),2))
    seen = set()
    for bits in product([0,1],repeat=len(pairs)):
        le = {(x,y) for x,y in product(X,repeat=2) if x==0 or y==n-1 or x==y}
        le.update(p for p,b in zip(pairs,bits) if b)
        if any((x,z) not in le for x,y in le for t,z in le if y==t):
            continue
        if frozenset(le) in seen:
            continue
        aut = []
        for p in permutations(X):
            img = frozenset((p[x],p[y]) for x,y in le)
            seen.add(img)
            if img==le:
                aut.append(p)
        def sup(s):
            return next((u for u in s if all((x,u) in le for x in s)),None)
        def inf(s):
            return next((u for u in s if all((u,x) in le for x in s)),None)
        meet = tuple(sup([z for z in X if (z,x) in le and (z,y) in le])
                     for x,y in product(X,repeat=2))
        join = tuple(inf([z for z in X if (x,z) in le and (y,z) in le])
                     for x,y in product(X,repeat=2))
        if None not in meet+join:
            yield le,meet,join,aut

def monoids(n,join,aut):
    X = range(n)
    maps = [(0,)+v for v in product(X,repeat=n-1)
            if all(((0,)+v)[join[x*n+y]]==join[v[x-1]*n+v[y-1]]
                   for x,y in combinations(range(1,n),2))]
    allowed = [{m[:i] for m in maps} for i in range(n+1)]
    for e in X:
        if min(p[e] for p in aut)!=e:
            continue
        stab = [p for p in aut if p[e]==e]
        choices = [[m for m in maps if m[e]==x and (x!=e or m==tuple(X))
                    and (x!=0 or not any(m))] for x in X]
        def extend(rows):
            i = len(rows)
            if i==n:
                if any(rows[rows[x][y]][z]!=rows[x][rows[y][z]]
                       for x,y,z in product(X,repeat=3)):
                    return
                for p in stab:
                    inv = tuple(p.index(x) for x in X)
                    if tuple(tuple(p[rows[inv[x]][inv[y]]] for y in X) for x in X)<rows:
                        return
                yield e,rows
                return
            for row in choices[i]:
                new = rows+(row,)
                if all(col in allowed[i+1] for col in zip(*new)):
                    yield from extend(new)
        yield from extend(())

def models(n):
    X = range(n)
    for j,(le,meet,join,aut) in enumerate(lattices(n),1):
        for e,m in monoids(n,join,aut):
            # The greatest candidate is last in the linear extension.
            left = tuple(max(y for y in X if (m[x][y],z) in le)
                         for x,z in product(X,repeat=2))
            right = tuple(max(x for x in X if (m[x][y],z) in le)
                          for z,y in product(X,repeat=2))
            for x,y,z in product(X,repeat=3):
                assert ((m[x][y],z) in le)==((y,left[n*x+z]) in le)==((x,right[n*z+y]) in le)
            a = Algebra(n,(('unit',0,(e,)),('meet',2,meet),('join',2,join),
                           ('mul',2,sum(m,())),('ldiv',2,left),('rdiv',2,right)))
            yield j,a

def catalogue():
    names = {1:['C1'],2:['C2'],3:['C3'],4:['B2','C4'],
             5:['M3','N5','B2+1','1+B2','C5']}
    for n in range(1,6):
        for i,(j,a) in enumerate(models(n),1):
            v = {s:t for s,k,t in a.ops}
            m = v['mul']
            cons = sorted(a.congruences())
            nonzero = [p for p in cons if len(set(p))<n]
            mon = [p for p in nonzero if all(all(q[x]==q[p[x]] for x in range(n))
                                             for q in nonzero)]
            assert bool(mon)==a.si()
            yield dict(id=f'RL{n}-{i:03}',shape=names[n][j-1],si=bool(mon),
                       simple=len(cons)==2,integral=v['unit'][0]==n-1,
                       commutative=all(m[x*n+y]==m[y*n+x] for x,y in combinations(range(n),2)),
                       idempotent=all(m[x*n+x]==x for x in range(n)),
                       monolith=mon[0] if mon else None,congruences=cons,**record(a))

def lean(rows):
    out = ['import UniversalAlgebra.Structures.ResiduatedLattice','import UniversalAlgebra.Finite.Compute',
           'namespace RL5','open UniversalAlgebra UniversalAlgebra.ResiduatedLattice UniversalAlgebra.Search',
           'def checks : Checks Sym := symbols ⟨[⟨0,.unit⟩,⟨2,.meet⟩,⟨2,.join⟩,⟨2,.mul⟩,⟨2,.ldiv⟩,⟨2,.rdiv⟩],by rintro ⟨_,s⟩; cases s <;> simp⟩',
           '''
structure Entry where
  name : String
  predSize : Nat
  unit : Nat
  tables : List String
  si : Bool
  conCount : Nat

def Entry.table (d : Entry) : Table Sym :=
  let n := d.predSize+1
  let data := (d.tables.map fun s => (s.toList.map fun c => c.toNat - 48).toArray).toArray
  let bin := fun (k : Nat) (a : Fin 2 → Fin n) =>
    Fin.ofNat n ((data.getD k #[]).getD ((a 0).val * n + (a 1).val) 0)
  let ops : Ops Sym (Fin n) := {
    act := fun {_} s a => match s with
      | .unit => Fin.ofNat n d.unit
      | .meet => bin 0 a
      | .join => bin 1 a
      | .mul => bin 2 a
      | .ldiv => bin 3 a
      | .rdiv => bin 4 a }
  ⟨⟨Fin n,Free.raw ops⟩,Enum.fin n,inferInstanceAs (DecidableEq (Fin n))⟩

def valid (D : Table Sym) {n} {l r : Term Sym n} (_ : Law n l r) : Bool := by
  letI := D.eq
  let P := fun ρ : Fin n → D => @eval Sym n D D.alg.model.ops ρ l = @eval Sym n D D.alg.model.ops ρ r
  exact @decide _ ((D.el.tuples n).all P)

def allLaws (D : Table Sym) : Bool :=
''']
    laws = ['meet_idem','join_idem','meet_comm','join_comm','meet_assoc','join_assoc',
            'meet_absorb','join_absorb','mul_assoc','unit_mul','mul_unit','mul_mono₂',
            'mul_mono₁','ldiv_mono','rdiv_mono','ldiv_unit','rdiv_unit','ldiv_eval','rdiv_eval']
    out.append('  '+' &&\n  '.join('valid D Law.'+s for s in laws))
    out.append('''
def verify (d : Entry) : Bool :=
  let D := d.table
  let parts := D.canonical checks
  let verdict := @decide _ (D.siFrom parts (D.canonical_cover checks))
  allLaws D && verdict == d.si && parts.length == d.conCount
''')
    for n in range(1,6):
        out.append(f'def size{n} : List Entry := [')
        entries = []
        for a in rows:
            if a['size']!=n: continue
            v = {o['symbol']:o['values'] for o in a['operations']}
            tables = [''.join(map(str,v[k])) for k in ('meet','join','mul','ldiv','rdiv')]
            entries.append('  ⟨"%s",%d,%d,%s,%s,%d⟩'%(a['id'],n-1,v['unit'][0],
                json.dumps(tables),str(a['si']).lower(),len(a['congruences'])))
        out.append(',\n'.join(entries)+']')
    out.append('def all := size1 ++ size2 ++ size3 ++ size4 ++ size5')
    out.append('def irreducibles := all.filter Entry.si')
    out.append('#guard irreducibles.length == 171')
    out.append('#guard all.all verify')
    out.append('end RL5')
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    root = Path(__file__).resolve().parents[2]
    dest = root/'Catalogue'
    dest.mkdir(exist_ok=True)
    rows = list(catalogue())
    sis = [a for a in rows if a['si']]
    (dest/'RL-si.json').write_text(json.dumps(sis,ensure_ascii=False,indent=1))
    (dest/'RL-all.json').write_text(json.dumps(rows,ensure_ascii=False,indent=1))
    (root/'Examples'/'Residuated'/'ResiduatedCatalogue.lean').write_text(lean(rows))
    for n in range(1,6):
        s = [a for a in sis if a['size']==n]
        print(n,len(s),*[sum(a[k] for a in s) for k in ('simple','commutative','integral','idempotent')])
    print('Excluded:',[a['id'] for a in rows if not a['si']])
