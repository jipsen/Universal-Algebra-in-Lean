import UniversalAlgebra.Derive.Reflect
import UniversalAlgebra.Derive.ElabSupport

namespace UniversalAlgebra.ElabSupport
open Lean Elab Command Parser.Term Reflect

partial def encodeTerm (sym : Name) (t : Tree) : CommandElabM Lean.Term := do
  match t with
  | .var i => `(UniversalAlgebra.Term.var $(numeral i))
  | .app field args =>
    let ts ← args.mapM (encodeTerm sym)
    let v ← tuple ts
    `(UniversalAlgebra.Term.app $(mkCIdent (sym ++ field)) $v)

def family (id : Name) (ops : Array Op) : CommandElabM Unit := do
  let ty := mkIdent id
  let ctors ← ops.mapM fun op =>
    `(Parser.Command.ctor| | $(mkIdent op.field):ident : $ty $(numeral op.arity))
  elabCommand (← `(inductive $ty:ident : Nat → Type where $ctors:ctor*))

end UniversalAlgebra.ElabSupport
