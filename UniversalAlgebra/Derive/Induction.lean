import UniversalAlgebra.Derive.Algebra
import UniversalAlgebra.Logic.Consequence

/-!
# Induction on a free algebra using the operations of its class

Each basic operation takes one argument per input, followed by the corresponding
induction hypotheses. A constant therefore contributes a single base case.
-/

namespace UniversalAlgebra.Automation
open Lean Elab Command Parser.Term Reflect

def deriveInduction (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let fr := mkCIdent (cls ++ `Free)
  let gen := mkCIdent (cls ++ `Free.gen)
  let inst := mkCIdent (cls ++ `instFree)
  let law := mkCIdent (cls ++ `Law)
  let name := mkIdent (cls ++ `Free.induction)
  let recId := mkCIdent (cls ++ `Sym.casesOn)
  -- Keep named arguments and the generator case accessible in proofs using
  -- `induction q using C.Free.induction`.
  let X := mkIdent `X
  let P := mkIdent `P
  let hv := mkIdent `hgen
  let q := mkIdent `q
  let ops ← `((UniversalAlgebra.Free.model $law $X).ops)
  let mut binders := #[]
  let mut cases := #[]
  for op in p.ops do
    let h := mkIdent (Name.mkSimple ("h_" ++ op.field.toString))
    let xs := vars "x" op.arity
    let args := xs.map (fun x => (⟨x.raw⟩ : Lean.Term))
    let value ← applyOp op (← `($fr $X)) (← `($inst $X)) args
    let params ← xs.mapM fun x => `(bracketedBinder| ($x:ident : $fr $X))
    let mut step ← `($P $value)
    for x in xs.reverse do step ← `($P $x → $step)
    if !xs.isEmpty then step ← `(∀ $params:bracketedBinder*, $step)
    binders := binders.push (← `(bracketedBinder| ($h:ident : $step)))
    -- The curried case packs its arguments into a tuple. Recover the original
    -- tuple by finite extensionality, including the empty tuple at arity zero.
    let sym := mkCIdent (cls ++ `Sym ++ op.field)
    let mut eta ← `(UniversalAlgebra.nil_ext _)
    let mut entries := #[]
    let mut ihs := #[]
    for i in [:op.arity] do
      let j : Lean.Term := ⟨Syntax.mkNumLit (toString i)⟩
      entries := entries.push (← `(_xs $j))
      ihs := ihs.push (← `(_ih $j))
      eta ← `(UniversalAlgebra.cons_ext rfl $eta)
    cases := cases.push (← `(fun _xs _ih =>
      Eq.mp (congrArg (fun ys => $P (@UniversalAlgebra.Ops.act _ _ $ops _ $sym ys)) $eta)
        ($h $entries* $ihs*)))
  let proof ← if cases.isEmpty then `(fun {_} f => nomatch f)
    else `(fun {n} f => @$recId (fun k s => ∀ xs : Fin k → $fr $X,
      (∀ i, $P (xs i)) → $P (@UniversalAlgebra.Ops.act _ _ $ops _ s xs)) n f $cases*)
  elabCommand (← `(theorem $name:ident {$X:ident : Type _} {$P:ident : $fr $X → Prop}
      ($hv:ident : ∀ x, $P ($gen x)) $binders:bracketedBinder* ($q:ident : $fr $X) : $P $q :=
    UniversalAlgebra.Free.induction (T := $law) (P := $P) $hv $proof $q))

end UniversalAlgebra.Automation
