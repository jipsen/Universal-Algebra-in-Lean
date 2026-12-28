import UniversalAlgebra.Derive.Reflect

namespace UniversalAlgebra.ElabSupport
open Lean Elab Command Parser.Term Reflect

/-- Validate a class command once, before invoking a specialized generator. -/
def declareClass (decl : Lean.Command) : CommandElabM Ident := do
  unless decl.raw.isOfKind ``Parser.Command.declaration &&
      decl.raw[1].isOfKind ``Parser.Command.structure &&
      decl.raw[1][0].isOfKind ``Parser.Command.classTk do
    throwError "expected a class declaration"
  let id : Ident := ⟨decl.raw[1][1][0]⟩
  elabCommand decl
  return id

end UniversalAlgebra.ElabSupport
