import UniversalAlgebra.Derive.Signature

namespace UniversalAlgebra.ElabSupport
open Lean Elab Command Parser.Term Reflect

def projectField (op : Op) (args : Array Lean.Term) : CommandElabM Lean.Term := do
  let mut obj ← `(c)
  for f in op.path do obj ← `(@$(mkCIdent f) A $obj)
  let vs ← (Array.range op.arity).mapM fun i => `(xs $(numeral i))
  `(@$(mkCIdent op.proj) A $obj $vs* $args*)

def reader (id : Name) (ops : Array Op) (ty : Lean.Term) : CommandElabM Lean.Term := do
  if ops.isEmpty then return ← `(fun {_} f => nomatch f)
  let cs ← ops.mapM fun op => do
    let rhs ← projectField op #[]
    `(fun xs => $rhs)
  `(fun {n} f => @$(mkCIdent (id ++ `casesOn)) (fun k _ => (Fin k → A) → $ty) n f $cs*)

/-- Curry an interpretation into the operation fields of a class instance. -/
def operationFields (id : Name) (ops : Array Op) (act : Lean.Term) :
    CommandElabM (Array (TSyntax ``Parser.Term.structInstField)) :=
  ops.mapM fun op => do
    let sym := mkCIdent (id ++ op.field)
    let rhs ← abstractArgs op.arity fun x => `($act $sym $x)
    `(structInstField| $(mkIdent op.field):ident := $rhs)

end UniversalAlgebra.ElabSupport
