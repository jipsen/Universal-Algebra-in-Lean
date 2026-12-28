import Lean

/-!
# Extract a finitary presentation from a Lean class

Reflection runs in the elaborator. Its result only guides code generation.
All statements about the resulting theory have to typecheck in the kernel.
-/

namespace UniversalAlgebra.Reflect
open Lean Meta

/-- Variables are numbered in binder order, starting at zero. -/
inductive Tree where
  | var (i : Nat)
  | app (field : Name) (args : Array Tree)
  deriving Repr, Inhabited

/-- A symbol in a flattened signature. The path runs from the original
class instance through its parent projections to the owner of the field. -/
structure Op where
  field : Name
  arity : Nat
  proj : Name
  path : Array Name
  deriving Repr, Inhabited

/-- A law together with the number of variables quantified by the field. -/
structure Law where
  field : Name
  arity : Nat
  proj : Name
  path : Array Name
  lhs : Tree
  rhs : Tree
  deriving Repr, Inhabited

structure Presentation where
  ops : Array Op
  laws : Array Law
  deriving Repr, Inhabited

/-- Match a fully applied operation of the current instance. In particular,
`HMul.hMul` with its canonical instance reduces to the projected `Mul.mul`.
Comparing the entire operator also checks the instance, so a different
interpretation of the same field name cannot silently be accepted. -/
partial def reify (ops : Array (Op × Expr)) (xs : Array Expr)
    (proj : Name) (e : Expr) : MetaM Tree := do
  let t := (← whnf e).consumeMData
  if let some i := xs.idxOf? t then
    return .var i
  for (op, fn) in ops do
    if op.arity ≤ t.getAppNumArgs && (← isDefEq (t.stripArgsN op.arity) fn) then
      let args := t.getAppArgsN op.arity
      return .app op.field (← args.mapM (reify ops xs proj))
  throwError "cannot reflect {proj}. Expected a variable or an operation of this class, got{indentExpr e}"

/-- A field of an ancestor is reached by a chain of projections, each taking
the same carrier and a structure on it. Record the chain in application order. -/
def projections (carrier self : Expr) (e : Expr) : MetaM (Array Name) := do
  match e with
  | .app (.app (.const f _) α) inst =>
    unless α == carrier do
      throwError "parent projection {f} must use the original carrier"
    return (← projections carrier self inst).push f
  | _ =>
    unless e == self do
      throwError "expected a parent with just the carrier parameter, got{indentExpr e}"
    return #[]

/-- Extract all inherited operations and identities. The expressions used to
recognize a field are formed on a single generic class instance, without
relying on typeclass search. -/
def inspectClass (cls : Name) : MetaM Presentation := do
  let env ← getEnv
  unless isClass env cls && isStructure env cls do
    throwError "{cls} must be a structure class"
  let decl ← getConstInfoInduct cls
  unless decl.numParams == 1 && decl.numIndices == 0 do
    throwError "{cls} must have exactly one carrier parameter"
  let c := mkConst cls (decl.levelParams.map Level.param)
  forallTelescope decl.type fun params _ => do
    let carrier := params[0]!
    let .sort (.succ (.param u)) := (← inferType carrier)
      | throwError "{cls} requires a universe-polymorphic carrier (A : Type u)"
    unless decl.levelParams == [u] do
      throwError "{cls} may depend only on its carrier universe"
    withLocalDeclD `self (mkApp c carrier) fun self => do
      let mut ops : Array (Op × Expr) := #[]
      let mut laws : Array Law := #[]
      for field in getStructureFieldsFlattened env cls false do
        let fn ← mkProjection self field
        let chain ← projections carrier self fn
        let some proj := chain.back? | throwError "missing projection for {cls}.{field}"
        let path := chain.pop
        let result ← forallTelescope (← inferType fn) fun xs ty => do
          for x in xs do
            unless (← inferType x) == carrier do
              throwError "{proj} may quantify only over carrier elements, got{indentExpr (← inferType x)}"
          if ty == carrier then return Sum.inl (Op.mk field xs.size proj path)
          let some (α, l, r) := ty.eq?
            | throwError "{proj} must be an operation or a universally quantified equation"
          unless α == carrier do
            throwError "{proj} must be an equation between carrier elements"
          return Sum.inr (Law.mk field xs.size proj path
            (← reify ops xs proj l) (← reify ops xs proj r))
        match result with
        | .inl op => ops := ops.push (op, fn)
        | .inr law => laws := laws.push law
      return { ops := ops.map Prod.fst, laws }

end UniversalAlgebra.Reflect
