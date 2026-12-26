import Equational.DeriveInduction
import Equational.DerivePresented
import Equational.DeriveFree
import Equational.DeriveAlgebra
import Equational.Reflect
import Equational.Bridge

/-!
# From a class presentation to an algebraic theory

The elaborator produces two inductive families and explicit inverse maps.
The products below use the same generic theorem for every generated theory.
-/

namespace Equational.Generate
open Lean Elab Command Parser.Term Reflect

private def numeral (i : Nat) : Lean.Term := ⟨Syntax.mkNumLit (toString i)⟩

private def tuple (xs : Array Lean.Term) : CommandElabM Lean.Term := do
  let mut v ← `(Equational.nil)
  for x in xs.reverse do
    v ← `(Equational.cons $x $v)
  return v

private partial def encode (sym : Name) (t : Tree) : CommandElabM Lean.Term := do
  match t with
  | .var i => `(Equational.Term.var $(numeral i))
  | .app field args =>
    let ts ← args.mapM (encode sym)
    let v ← tuple ts
    `(Equational.Term.app $(mkCIdent (sym ++ field)) $v)

private def declareTheory (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let symId := mkIdent (cls ++ `Sym)
  let ctors ← p.ops.mapM fun op => do
    let field := mkIdent op.field
    `(Parser.Command.ctor| | $field:ident : $symId $(numeral op.arity))
  elabCommand (← `(inductive $symId:ident : Nat → Type where
    $ctors:ctor*))
  let lawId := mkIdent (cls ++ `Law)
  let sym := mkCIdent (cls ++ `Sym)
  let laws ← p.laws.mapM fun law => do
    let field := mkIdent law.field
    let l ← encode (cls ++ `Sym) law.lhs
    let r ← encode (cls ++ `Sym) law.rhs
    `(Parser.Command.ctor| | $field:ident : $lawId $(numeral law.arity) $l $r)
  elabCommand (← `(inductive $lawId:ident :
      (m : Nat) → Equational.Term $sym m → Equational.Term $sym m → Prop where
    $laws:ctor*))

-- A parent projection path gives an explicit term even when more than one
-- instance for the carrier is in scope.
private def project (path : Array Name) (field : Name) (arity : Nat) :
    CommandElabM Lean.Term := do
  let mut parent ← `(c)
  for f in path do
    parent ← `(@$(mkCIdent f) A $parent)
  let args ← (Array.range arity).mapM fun i => `(_xs $(numeral i))
  `(fun _xs => @$(mkCIdent field) A $parent $args*)

-- Interpret each symbol by its original projection. Each reflected axiom
-- reduces to a projection of the corresponding law, applied to the valuation.
private def forward (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let cId := mkCIdent cls
  let sym := mkCIdent (cls ++ `Sym)
  let law := mkCIdent (cls ++ `Law)
  let casesOn := mkCIdent (cls ++ `Sym.casesOn)
  let recId := mkCIdent (cls ++ `Law.rec)
  let ops ← p.ops.mapM fun op => project op.path op.proj op.arity
  let laws ← p.laws.mapM fun l => project l.path l.proj l.arity
  let opId := mkIdent (cls ++ `toOps)
  -- With no constructors, Lean regards the indices as parameters.
  -- Empty elimination works regardless of the resulting recursor signature.
  let act ← if ops.isEmpty then `(fun {_} f => nomatch f)
    else `(fun {n} f => @$casesOn (fun k _ => (Fin k → A) → A) n f $ops*)
  elabCommand (← `(abbrev $opId:ident {A : Type _} (c : $cId A) :
      Equational.Ops $sym A where
    act := $act))
  let toOps := mkCIdent (cls ++ `toOps)
  let toId := mkIdent (cls ++ `toModel)
  let holds ← if laws.isEmpty then `(fun {_ _ _} e => nomatch e)
    else `(fun {n l r} e => (@$recId
      (fun m lhs rhs _ => ∀ ρ : Fin m → A,
        @Equational.eval _ m A ($toOps c) ρ lhs = @Equational.eval _ m A ($toOps c) ρ rhs)
      $laws* n l r e))
  elabCommand (← `(def $toId:ident {A : Type _} (c : $cId A) :
      Equational.Model $law A where
    ops := $toOps c
    laws := @Equational.Models.mk _ _ _ ($toOps c) $holds))

private def abstractArgs (arity : Nat) (mkBody : Lean.Term → CommandElabM Lean.Term) :
    CommandElabM Lean.Term := do
  let xs ← (Array.range arity).mapM fun _ => mkIdent <$> liftCoreM (mkFreshUserName `x)
  let v ← tuple (xs.map fun x => ⟨x.raw⟩)
  let body ← mkBody v
  if xs.isEmpty then return body
  `(@fun $xs* => $body)

-- Curry the model's interpretation into fields. Instantiate the semantic
-- equations on a tuple of variables, then push evaluation through each tuple.
private def backward (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let mut fs := #[]
  for op in p.ops do
    let field := mkIdent op.field
    let sym := mkCIdent (cls ++ `Sym ++ op.field)
    let rhs ← abstractArgs op.arity fun v => `(@Equational.Ops.act _ A M.ops _ $sym $v)
    fs := fs.push (← `(structInstField| $field:ident := $rhs))
  for law in p.laws do
    let field := mkIdent law.field
    let ax := mkCIdent (cls ++ `Law ++ law.field)
    let rhs ← abstractArgs law.arity fun v => `(by
      have h := @Equational.Models.holds _ _ _ M.ops M.laws _ _ _ $ax $v
      simp only [Equational.eval, Equational.eval_cons, Equational.eval_nil] at h
      exact h)
    fs := fs.push (← `(structInstField| $field:ident := $rhs))
  let ofId := mkIdent (cls ++ `ofModel)
  let c := mkCIdent cls
  let law := mkCIdent (cls ++ `Law)
  elabCommand (← `(abbrev $ofId:ident {A : Type _} (M : Equational.Model $law A) :
      $c A := { $fs:structInstField,* }))

-- On the class side, eta and proof irrelevance suffice. On the model side
-- one must also show that tabulating a finite tuple recovers the tuple.
private def inverses (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let c := mkCIdent cls
  let law := mkCIdent (cls ++ `Law)
  let ofM := mkCIdent (cls ++ `ofModel)
  let toM := mkCIdent (cls ++ `toModel)
  let left := mkIdent (cls ++ `ofModel_toModel)
  elabCommand (← `(theorem $left:ident {A : Type _} (c : $c A) :
      $ofM ($toM c) = c := rfl))
  let right := mkIdent (cls ++ `toModel_ofModel)
  let recId := mkCIdent (cls ++ `Sym.rec)
  let args ← p.ops.mapM fun op => do
    let sym := mkCIdent (cls ++ `Sym ++ op.field)
    let mut proof ← `(Equational.nil_ext _)
    for _ in [:op.arity] do
      proof ← `(Equational.cons_ext rfl $proof)
    `(fun _xs => congrArg (@Equational.Ops.act _ _ M.ops _ $sym) $proof)
  let extProof ← if args.isEmpty then `(fun {_} f => nomatch f)
    else `(fun {n} f =>
      @$recId (fun k s => ∀ xs : Fin k → A,
        @Equational.Ops.act _ _ ($toM ($ofM M)).ops _ s xs =
        @Equational.Ops.act _ _ M.ops _ s xs) $args* n f)
  elabCommand (← `(theorem $right:ident {A : Type _} (M : Equational.Model $law A) :
      $toM ($ofM M) = M := Equational.Model.ext $extProof))
  let rep := mkIdent (cls ++ `representation)
  let ofTo := mkCIdent (cls ++ `ofModel_toModel)
  let toOf := mkCIdent (cls ++ `toModel_ofModel)
  elabCommand (← `(def $rep:ident : Equational.Representation $c $law where
    toModel := @$toM
    ofModel := @$ofM
    of_to := @$ofTo
    to_of := @$toOf))

private def products (cls : Name) : CommandElabM Unit := do
  let c := mkCIdent cls
  let ofM := mkCIdent (cls ++ `ofModel)
  let toM := mkCIdent (cls ++ `toModel)
  let prodId := mkIdent (cls ++ `instProd)
  let piId := mkIdent (cls ++ `instPi)
  elabCommand (← `(instance $prodId:ident {A : Type _} {B : Type _} [a : $c A] [b : $c B] :
      $c (A × B) := $ofM (Equational.Model.prod ($toM a) ($toM b))))
  elabCommand (← `(instance $piId:ident {I : Type _} {X : I → Type _} [a : ∀ i, $c (X i)] :
      $c (∀ i, X i) := $ofM (Equational.Model.pi (fun i => $toM (a i)))))

private def generate (id : Ident) (makeProducts : Bool) : CommandElabM Unit := do
  let cls ← resolveGlobalConstNoOverload id
  let p ← liftTermElabM <| inspectClass cls
  let names := #[`Sym, `Law, `toOps, `toModel, `ofModel, `toModel_ofModel,
    `ofModel_toModel, `representation, `Hom, `HomClass, `Con, `Alg, `category, `of,
    `Quotient, `instQuotient, `mkQ, `lift, `lift_unique, `lift_mkQ, `lift_comp_mkQ, `instAlg,
    `mkQ_surjective, `mkQ_eq_mkQ, `ker_mkQ, `Term, `Derives, `Entails, `evalTerm,
    `derives_iff_entails, `sound, `complete, `Free, `instFree, `Presented, `instPresented] ++
    (if makeProducts then #[`instProd, `instPi] else #[])
  for name in names do
    if (← getEnv).contains (cls ++ name) then
      throwError "cannot generate {cls ++ name}. This declaration already exists"
  -- Place generated names next to the class, even from another namespace.
  withScope (fun s => {s with currNamespace := .anonymous}) do
    declareTheory cls p
    forward cls p
    backward cls p
    inverses cls p
    Equational.Automation.deriveAlgebra cls p
    Equational.Automation.deriveFree cls p
    Equational.Automation.deriveInduction cls p
    Equational.Automation.derivePresented cls
    if makeProducts then products cls

/-- Generate the presentation, products, morphisms, congruences, quotients, category,
free algebras and deduction rules. -/
elab "derive_equational " id:ident : command => generate id true

/-- Generate the algebra API while retaining the existing product instances. -/
elab "derive_theory " id:ident : command => generate id false

/-- Declare an ordinary class and derive its full algebra and deduction API. -/
elab "equational " decl:command : command => do
  unless decl.raw.isOfKind ``Parser.Command.declaration &&
      decl.raw[1].isOfKind ``Parser.Command.structure &&
      decl.raw[1][0].isOfKind ``Parser.Command.classTk do
    throwError "expected a class declaration"
  let id : Ident := ⟨decl.raw[1][1][0]⟩
  elabCommand decl
  generate id true

private partial def displayTerm : Tree → String
  | .var i => s!"x{i}"
  | .app field args =>
    if args.isEmpty then field.toString
    else field.toString ++ "(" ++ String.intercalate ", " (args.toList.map displayTerm) ++ ")"

/-- Preview a class's flattened signature and equations without creating any declarations. -/
elab "#print_theory " id:ident : command => do
  let cls ← resolveGlobalConstNoOverload id
  let p ← liftTermElabM <| inspectClass cls
  let syms := p.ops.toList.map fun op => s!"{op.field}/{op.arity}"
  let eqs := p.laws.toList.map fun l =>
    s!"{l.field}  [{l.arity}]  {displayTerm l.lhs} = {displayTerm l.rhs}"
  logInfo (String.intercalate "\n" (([cls.toString] ++ syms) ++ eqs))

end Equational.Generate
