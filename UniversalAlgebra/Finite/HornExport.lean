import UniversalAlgebra.Horn.Finite
import Lean.Data.Json
namespace UniversalAlgebra.Horn.Finite
open Lean
variable {L : Signature.{0,0}} {n : Nat} (s : Alphabet L)

def termJSON : Term L.Func n → Json
  | .var i => toJson i.val
  | .app f args =>
    letI := s.feq
    Json.arr (#[toJson (s.funcs.items.idxOf ⟨_,f⟩)] ++
      (List.ofFn fun i => termJSON (args i)).toArray)
def atomJSON : Atom L n → Json
  | .eq x y => Json.arr #[toJson "=",termJSON s x,termJSON s y]
  | .rel p t =>
    letI := s.req
    Json.arr (#[toJson (s.funcs.items.length + s.rels.items.idxOf ⟨_,p⟩)] ++
      (List.ofFn fun i => termJSON s (t i)).toArray)
def exportTheory (cs : List (Clause L)) (ds : List (Denial L)) : Json :=
  Json.mkObj [("functions",toJson (s.funcs.items.map Sigma.fst)),
    ("relations",toJson (s.rels.items.map Sigma.fst)),
    ("rules",toJson ((cs.map fun c => Json.arr #[toJson c.n,
      toJson (c.premises.map (atomJSON s)),atomJSON s c.goal]) ++
      (ds.map fun d => Json.arr #[toJson d.n,toJson (d.premises.map (atomJSON s)),Json.null])))]

def offset {m k : Nat} (t : Fin k → Fin m) :=
  (List.ofFn t).foldl (fun a i => a*m+i.val) 0
def readTable (m : Nat) (f : Array (Array (Fin (m+1)))) (r : Array (Array Bool)) : Table L :=
  letI := s.feq
  letI := s.req
  tab (L := L) (m := m+1)
    (fun ⟨k,p,t⟩ => (f[s.funcs.items.idxOf ⟨k,p⟩]?.getD #[])[offset t]?.getD 0)
    (fun ⟨k,p,t⟩ => (r[s.rels.items.idxOf ⟨k,p⟩]?.getD #[])[offset t]?.getD false)
end UniversalAlgebra.Horn.Finite
