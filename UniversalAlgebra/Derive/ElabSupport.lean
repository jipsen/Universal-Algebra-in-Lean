import UniversalAlgebra.Basic.Bridge
import Lean

namespace UniversalAlgebra.ElabSupport
open Lean Elab Command Parser.Term
def numeral (i : Nat) : Lean.Term := ⟨Syntax.mkNumLit (toString i)⟩

def tuple (xs : Array Lean.Term) : CommandElabM Lean.Term := do
  let mut v ← `(UniversalAlgebra.nil)
  for x in xs.reverse do
    v ← `(UniversalAlgebra.cons $x $v)
  return v

def abstractArgs (arity : Nat) (mkBody : Lean.Term → CommandElabM Lean.Term) :
    CommandElabM Lean.Term := do
  let xs ← (Array.range arity).mapM fun _ => mkIdent <$> liftCoreM (mkFreshUserName `x)
  let v ← tuple (xs.map fun x => ⟨x.raw⟩)
  let body ← mkBody v
  if xs.isEmpty then return body
  `(@fun $xs* => $body)

end UniversalAlgebra.ElabSupport
