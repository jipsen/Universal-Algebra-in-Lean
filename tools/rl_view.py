"""Write the offline catalogue and one CSV record per SI isomorphism type."""
from pathlib import Path
import json,csv

root=Path(__file__).resolve().parents[1]/'Catalogue'
data=json.loads((root/'RL-si.json').read_text())
with (root/'RL-si.csv').open('w',newline='') as f:
    w=csv.writer(f)
    fields=['id','size','shape','simple','integral','commutative','idempotent']
    w.writerow(fields+['congruence_count','monolith','unit','meet','join','mul','ldiv','rdiv'])
    for a in data:
        v={o['symbol']:o['values'] for o in a['operations']}
        w.writerow([a[k] for k in fields]+[len(a['congruences']),a['monolith']]+
                   [v[k][0] if k=='unit' else v[k] for k in ['unit','meet','join','mul','ldiv','rdiv']])
page="""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Residuated lattices · SI catalogue</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f6f2;color:#142f39;font:15px/1.5 system-ui,sans-serif}
main,header{max-width:1130px;margin:auto;padding:20px}header{padding-bottom:0}
h1,h2{font:normal 36px Georgia,serif;margin:8px 0}h2{font-size:29px}h3{margin:0 0 10px;font-size:16px}
small{font-weight:700;letter-spacing:2px;color:#116a65}p{margin:6px 0 14px}
section,nav,article{background:white;border:1px solid #dbe2df;border-radius:10px;padding:16px}
section{display:flex;flex-wrap:wrap;gap:10px;align-items:center}
select,input,button{font:inherit;border:1px solid #c9d7d4;border-radius:6px;background:white;color:inherit;padding:6px}
button{cursor:pointer}button:hover{background:#dfece8}#list button{width:100%;display:flex;justify-content:space-between;border:0;margin-bottom:2px;padding:8px}
#list .selected{background:#135c5a;color:white}#list{max-height:690px;overflow:auto;margin-top:10px}
#grid{display:grid;grid-template-columns:222px auto;gap:14px;margin-top:14px}
#tables{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:12px;margin-top:14px}
table{border-collapse:collapse;text-align:center;font-variant-numeric:tabular-nums;width:100%}
td,th{border:1px solid #e0e7e3;padding:3px}th{background:#eff3f2;color:#116a65}th.u{background:#ffe8b7;color:#573715}
#intro{display:flex;align-items:center;gap:24px;flex-wrap:wrap}
#intro div{flex:1;min-width:190px}svg{width:160px;height:170px}
.pill{border-radius:6px;background:#e4f3ee;display:inline-block;margin:2px;padding:3px 7px;font-size:13px}
#con{margin-top:14px}code{color:#115753}#list span{opacity:.8}summary{cursor:pointer}
@media(max-width:720px){#grid{grid-template-columns:1fr}#list{max-height:150px}main,header{padding:10px}h1{font-size:30px}}
</style>
<header><small>FINITE UNIVERSAL ALGEBRA &nbsp; / &nbsp; 02–05</small>
<h1>Subdirectly irreducible residuated lattices</h1>
<p>171 isomorphism types · 1 of size two, 3 of size three, 19 of size four and 148 of size five.</p></header>
<main><section id="filters"><input aria-label="Search by ID" placeholder="Find RL5-083" id="query" size="14">
<select id="size" aria-label="Size"><option value="">All sizes</option><option>2</option><option>3</option><option>4</option><option>5</option></select>
<select id="shape" aria-label="Lattice"><option value="">All lattices</option></select>
<button id="reset">Reset</button></section>
<div id="grid"><nav><strong id="count"></strong><div id="list"></div></nav>
<div><article id="intro"></article><div id="tables"></div><article id="con"></article></div></div>
<p>Rows give the first argument, columns the second. Gold headers mark the unit e.
The residuals satisfy x·y ≤ z ⇔ y ≤ x ∖ z ⇔ x ≤ z / y. The diagram shows the lattice order, increasing upward.</p>
<p>C denotes a chain, B2 the four-element Boolean lattice. B2+1 adds a new top and 1+B2 adds a new bottom. M3 is the diamond and N5 the pentagon.
IDs follow the full enumeration, so gaps indicate excluded algebras.</p></main>
<script>
const data=DATA, $=id=>document.getElementById(id), props=['simple','commutative','integral','idempotent']
for(let s of new Set(data.map(a=>a.shape)))$('shape').add(new Option(s,s))
for(let k of props){let sel=document.createElement('select');sel.id=k;sel.setAttribute('aria-label',k)
sel.add(new Option(k[0].toUpperCase()+k.slice(1)+'?',''));sel.add(new Option(k,'true'));sel.add(new Option('Non-'+k,'false'));$('filters').insertBefore(sel,$('reset'))}
function blocks(p){return [...new Set(p)].map(v=>'{'+p.flatMap((x,i)=>x==v?[i]:[]).join(', ')+'}').join(' ')}
function view(a){
for(let b of $('list').children)b.classList.toggle('selected',!!a&&b.dataset.id==a.id)
if(!a){$('intro').textContent='No matches. Change the filters or reset.';$('tables').innerHTML=$('con').innerHTML='';return}
const n=a.size,X=Array.from({length:n},(_,i)=>i),ops=Object.fromEntries(a.operations.map(o=>[o.symbol,o.values])),e=ops.unit[0]
const le=(x,y)=>ops.meet[x*n+y]==x,edges=[]
for(let x of X)for(let y of X)if(x!=y&&le(x,y)&&!X.some(z=>z!=x&&z!=y&&le(x,z)&&le(z,y)))edges.push([x,y])
const height=X.map(()=>0)
for(let [x,y] of edges)height[y]=Math.max(height[y],height[x]+1)
const pos=X.map(i=>{let row=X.filter(x=>height[x]==height[i]);return [160*(1+row.indexOf(i))/(1+row.length),150-130*height[i]/height[n-1]]})
if(a.shape=='N5')pos[1]=[35,85],pos[2][0]=pos[3][0]=120
const svg='<svg viewBox="0 0 160 170" aria-label="Hasse diagram">'+edges.map(([i,j])=>'<line stroke="#638589" stroke-width="2" x1="'+pos[i][0]+'" y1="'+pos[i][1]+'" x2="'+pos[j][0]+'" y2="'+pos[j][1]+'"/>').join('')+
pos.map(([x,y],i)=>'<circle cx="'+x+'" cy="'+y+'" r="13" stroke="#185956" fill="'+(i==e?'#ffe8b7':'#fff')+'"/><text x="'+x+'" y="'+(y+5)+'" text-anchor="middle">'+i+'</text>').join('')+'</svg>'
$('intro').innerHTML=svg+'<div><small>'+a.shape+' · SIZE '+n+'</small><h2>'+a.id+'</h2><p>Unit e = '+e+' &nbsp; · &nbsp; '+a.congruences.length+' congruences</p>'+props.filter(k=>a[k]).map(k=>'<span class="pill">'+k+'</span>').join('')+'<p><b>Monolith</b> '+blocks(a.monolith)+'</p></div>'
const th=i=>'<th class="'+(i==e?'u':'')+'">'+i+'</th>'
$('tables').innerHTML=Object.entries({mul:'Product ·',ldiv:'Left residual ∖',rdiv:'Right residual /',meet:'Meet ∧',join:'Join ∨'}).map(([k,t])=>'<article><h3>'+t+'</h3><table><tr><th></th>'+X.map(th).join('')+'</tr>'+X.map(i=>'<tr>'+th(i)+X.map(j=>'<td>'+ops[k][n*i+j]+'</td>').join('')+'</tr>').join('')+'</table></article>').join('')
$('con').innerHTML='<details><summary>All congruences</summary>'+a.congruences.slice().reverse().map(p=>'<p>'+blocks(p)+'</p>').join('')+'</details>'
}
function filter(){
let list=data.filter(a=>['size','shape',...props].every(k=>!$(k).value||$(k).value==String(a[k]))&&a.id.includes($('query').value.toUpperCase().trim()))
$('count').textContent=list.length+' of '+data.length;$('list').innerHTML=''
for(let a of list){let b=document.createElement('button');b.dataset.id=a.id;b.innerHTML=a.id+'<span>'+a.shape+'</span>';b.onclick=()=>view(a);$('list').append(b)}
view(list[0]);$('list').scrollTop=0
}
$('filters').oninput=filter;$('reset').onclick=()=>{for(let x of document.querySelectorAll('select,input'))x.value='';filter()};filter()
</script></html>"""
(root/'RL-si.html').write_text(page.replace('DATA',json.dumps(data,separators=(',',':'))))
