"""Table interchange and finite searches. Run python3 -m tools.conversion.ua -h."""
import argparse
import json
import re
import sqlite3
import xml.etree.ElementTree as ET
from itertools import product
from pathlib import Path
from tools.search.finite import Algebra, catalogue, covers, dot, downsets, ideal_covers


def record(a):
    return dict(size=a.n, operations=[dict(symbol=s,arity=k,values=v) for s,k,v in a.ops])


def read_record(r):
    return Algebra(r['size'],tuple((o['symbol'],o['arity'],tuple(o['values']))
                                   for o in r['operations']))


def portable(a):
    def nest(v,k):
        return [nest(v,k-1) for _ in range(a.n)] if k else next(v)
    return [a.n,[],[['function',s,k,nest(iter(v),k)] for s,k,v in a.ops]]


def from_portable(r):
    n,_,ops = r
    def flatten(v,k):
        if k == 0:
            yield v
        elif type(k) is int and k > 0 and isinstance(v,list) and len(v) == n:
            for x in v:
                yield from flatten(x,k-1)
        else:
            raise ValueError('bad nested table')
    if any(o[0] != 'function' for o in ops):
        raise ValueError('relations unsupported')
    return Algebra(n,tuple((s,k,tuple(flatten(v,k))) for _,s,k,v in ops))


SYMBOL = r"[a-zA-Z0-9_$]+|[-+*/^=<>!&|~?'@:#\\]+"
MODEL = re.compile(r'\binterpretation\s*\(\s*(\d+)\s*,\s*\[[^\]]*\]\s*,\s*\[(.*?)\]\s*\)\s*\.',re.S)
OP = re.compile(r'\s*function\s*\(\s*('+SYMBOL+r')\s*(?:\(\s*(_(?:\s*,\s*_)*)\s*\))?\s*,\s*\[([^\]]*)\]\s*\)')


def numbers(s):
    return tuple(int(x) for x in s.split(','))


def mace(text):
    text = re.sub(r'%[^\n]*','',text)
    models = list(MODEL.finditer(text))
    if not models or len(models) != len(re.findall(r'\binterpretation\s*\(',text)):
        raise ValueError('missing or malformed interpretation')
    for model in models:
        n,body = model.groups()
        ops = []
        body = body.strip()
        while body:
            m = OP.match(body)
            if not m:
                raise ValueError('expected a total function near '+body[:40])
            name,args,table = m.groups()
            ops.append((name,(args or '').count('_'),numbers(table)))
            body = body[m.end():].strip()
            if body:
                if not body.startswith(',') or not body[1:].strip():
                    raise ValueError('invalid function separator')
                body = body[1:]
        yield Algebra(int(n),tuple(ops))


def standard(a):
    ops = []
    for s,k,v in a.ops:
        if not re.fullmatch(SYMBOL,s):
            raise ValueError('unsupported LADR symbol '+s)
        args = '('+','.join(['_']*k)+')' if k else ''
        ops.append(f'function({s}{args}, {list(v)})')
    return f'interpretation({a.n}, [], [\n  '+',\n  '.join(ops)+'\n]).\n'


def xml(a):
    root = ET.Element('algebra')
    node = ET.SubElement(root,'basicAlgebra')
    ET.SubElement(node,'algName').text = 'Lean'
    ET.SubElement(node,'cardinality').text = str(a.n)
    ops = ET.SubElement(node,'operations')
    for s,k,v in a.ops:
        op = ET.SubElement(ops,'op')
        sym = ET.SubElement(op,'opSymbol')
        ET.SubElement(sym,'opName').text = s
        ET.SubElement(sym,'arity').text = str(k)
        arr = ET.SubElement(ET.SubElement(op,'opTable'),'intArray')
        for j,x in enumerate(product(range(a.n),repeat=max(0,k-1))):
            row = ET.SubElement(arr,'row')
            if x:
                row.set('r',str(list(x)))
            row.text = ','.join(map(str,v[j*a.n:(j+1)*a.n]))
    ET.indent(root)
    return ET.tostring(root,encoding='unicode')


def from_xml(text):
    root = ET.fromstring(text)
    if root.tag != 'algebra' or len(root) != 1 or root[0].tag != 'basicAlgebra':
        raise ValueError('expected one basicAlgebra')
    node = root[0]
    n = int(node.findtext('cardinality'))
    ops = []
    for op in node.find('operations'):
        if op.tag != 'op':
            raise ValueError('expected op')
        s = op.findtext('opSymbol/opName')
        k = int(op.findtext('opSymbol/arity'))
        v = []
        for j,row in enumerate(op.find('opTable/intArray')):
            nums = numbers(row.text)
            if row.tag != 'row' or len(nums) != (n if k else 1):
                raise ValueError('bad row')
            if 'r' in row.attrib:
                idx = json.loads(row.attrib['r'])
                if len(idx) != k-1 or any(i not in range(n) for i in idx):
                    raise ValueError('bad row index')
                z = 0
                for i in idx:
                    z = z*n+i
                if z != j:
                    raise ValueError('rows out of order')
            v.extend(nums)
        ops.append((s,k,tuple(v)))
    return Algebra(n,tuple(ops))


def lean(ds):
    if not ds or any(a.sig != ds[0].sig for a in ds):
        raise ValueError('Lean import needs one common signature')
    sig = ds[0].sig
    out = ['import UniversalAlgebra.Finite.TableIO','namespace Imported','open UniversalAlgebra UniversalAlgebra.Search',
           'inductive Sig : Nat → Type']
    syms, names = [], []
    for i,(s,k) in enumerate(sig):
        out.append(f'  | op{i} : Sig {k}')
        syms.append(f'⟨{k},.op{i}⟩')
        # Numeric character codes keep input strings out of Lean syntax.
        name = 'String.ofList (List.map Char.ofNat '+str(list(map(ord,s)))+')'
        names.append('('+name+', '+syms[-1]+')')
    out += ['def checks : Checks Sig := symbols ⟨['+','.join(syms)+
            '],by rintro ⟨_,op⟩; cases op <;> simp⟩',
            'def names : List (String × (Σ n, Sig n)) := ['+','.join(names)+']']
    for j,a in enumerate(ds):
        out += [f'abbrev ops{j} : Ops Sig (Fin {a.n}) where',
                ('  act op x := match op with' if sig else '  act op _ := nomatch op')]
        for i,(_,k,v) in enumerate(a.ops):
            idx = f'(List.ofFn x).foldl (fun t y => t * {a.n} + y.val) 0'
            out.append(f'    | .op{i} => (#{list(v)} : Array (Fin {a.n})).getD ({idx}) 0')
        out.append(f'def a{j} : Table Sig := ⟨⟨Fin {a.n}, Free.raw ops{j}⟩, Enum.fin {a.n}, inferInstanceAs (DecidableEq (Fin {a.n}))⟩')
        for i,(_,k,v) in enumerate(a.ops):
            out.append(f'#guard a{j}.values .op{i} == {list(v)}')
    out.append('def tables := ['+','.join(f'a{j}' for j in range(len(ds)))+']')
    return '\n'.join(out+['end Imported',''])


def load(path):
    path = Path(path)
    ext = path.suffix.lower()
    if ext in ('.db','.sqlite'):
        with sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True) as db:
            return [read_record(json.loads(r)) for r, in db.execute('SELECT data FROM algebras ORDER BY id')]
    text = path.read_text(encoding='utf8')
    if ext == '.ua':
        return [from_xml(text)]
    if ext in ('.json','.portable'):
        return [read_record(r) if isinstance(r,dict) else from_portable(r) for r in json.loads(text)]
    return list(mace(text))


def save(path,ds):
    path = Path(path)
    ext = path.suffix.lower()
    if ext in ('.db','.sqlite'):
        if path.exists():
            raise FileExistsError(path)
        with sqlite3.connect(path) as db:
            db.execute('CREATE TABLE algebras(id INTEGER PRIMARY KEY, size INTEGER, data TEXT)')
            db.executemany('INSERT INTO algebras(size,data) VALUES (?,?)',
                           [(a.n,json.dumps(record(a))) for a in ds])
        return
    if ext == '.ua':
        a, = ds
        data = xml(a)
    elif ext == '.lean':
        data = lean(ds)
    elif ext in ('.json','.portable'):
        data = json.dumps(list(map(record if ext == '.json' else portable,ds)),indent=2)
    elif ext in ('.mace4','.prover9','.standard','.out'):
        data = ''.join(map(standard,ds))
    else:
        raise ValueError('unknown destination format')
    with path.open('x',encoding='utf8') as f:
        f.write(data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source')
    p.add_argument('destination',nargs='?',help='new output file, format by extension')
    p.add_argument('--analyse',type=Path,help='create directory for SI, HS and downset results')
    args = p.parse_args()
    ds = load(args.source)
    if args.destination:
        save(args.destination,ds)
    if args.analyse:
        reps, lower = catalogue(ds)
        root = args.analyse
        root.mkdir()
        save(root/'si.json',reps)
        (root/'hs.dot').write_text(dot(covers(lower),[f'A{i} ({a.n})' for i,a in enumerate(reps)]))
        ideals = list(downsets(lower))
        (root/'order.json').write_text(json.dumps(dict(covers=list(covers(lower)),
            downsets=[dict(maxima=m, members=sorted(d)) for m,d in ideals]),indent=2))
        (root/'downsets.dot').write_text(dot(ideal_covers(ideals),[str(sorted(d)) for _,d in ideals]))
    if not (args.destination or args.analyse):
        p.error('supply a destination or --analyse')


if __name__ == '__main__':
    main()
