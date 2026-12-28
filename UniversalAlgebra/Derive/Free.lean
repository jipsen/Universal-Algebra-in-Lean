import UniversalAlgebra.Derive.Algebra
import UniversalAlgebra.Logic.Consequence

/-!
# Specializing free algebras and deduction to an ordinary Lean class

The syntax constructors below are curried like their corresponding fields.
Each proof rule for an identity is an instance of the generic axiom rule.
This keeps syntax separate from the quotient in which the laws hold.
-/

namespace UniversalAlgebra.Automation
open Lean Elab Command Parser.Term Reflect

private def termAliases (cls : Name) : CommandElabM Unit := do
  let X := mkIdent `X
  let A := mkIdent `A
  let c := mkCIdent cls
  let sym := mkCIdent (cls ++ `Sym)
  let law := mkCIdent (cls ++ `Law)
  let ops := mkCIdent (cls ++ `toOps)
  let rep := mkCIdent (cls ++ `representation)
  let termId := mkIdent (cls ++ `Term)
  let derId := mkIdent (cls ++ `Derives)
  let entId := mkIdent (cls ++ `Entails)
  let evalId := mkIdent (cls ++ `evalTerm)
  elabCommand (← `(abbrev $termId:ident ($X:ident : Type _) := UniversalAlgebra.TermOn $sym $X))
  let tm := mkCIdent (cls ++ `Term)
  elabCommand (← `(abbrev $derId:ident {$X:ident : Type _} (p q : $tm $X) :=
      UniversalAlgebra.Derives $law p q))
  elabCommand (← `(abbrev $entId:ident {$X:ident : Type _} (p q : $tm $X) :=
      UniversalAlgebra.Representation.Valid $rep p q))
  elabCommand (← `(abbrev $evalId:ident {$X:ident : Type _} {$A:ident : Type _} [a : $c $A]
      (ρ : $X → $A) (p : $tm $X) := @UniversalAlgebra.TermOn.eval _ $X $A ($ops a) ρ p))
  let der := mkCIdent (cls ++ `Derives)
  let ent := mkCIdent (cls ++ `Entails)
  let ev := mkCIdent (cls ++ `evalTerm)
  let sound := mkIdent (cls ++ `sound)
  let iffId := mkIdent (cls ++ `derives_iff_entails)
  let complete := mkIdent (cls ++ `complete)
  let toM := mkCIdent (cls ++ `toModel)
  elabCommand (← `(theorem $sound:ident {$X:ident : Type _} {p q : $tm $X} (d : $der p q)
      {$A:ident : Type _} [a : $c $A] (ρ : $X → $A) : $ev ρ p = $ev ρ q :=
    UniversalAlgebra.Derives.sound d ($toM a) ρ))
  elabCommand (← `(theorem $iffId:ident {$X:ident : Type _} {p q : $tm $X} :
      $der p q ↔ $ent p q :=
    UniversalAlgebra.derives_iff_entails.trans (UniversalAlgebra.Representation.valid_iff $rep).symm))
  let iffThm := mkCIdent (cls ++ `derives_iff_entails)
  elabCommand (← `(theorem $complete:ident {$X:ident : Type _} {p q : $tm $X} (h : $ent p q) :
      $der p q := Iff.mpr $iffThm h))

private def freeMaps (cls : Name) : CommandElabM Unit := do
  let X := mkIdent `X
  let Y := mkIdent `Y
  let A := mkIdent `A
  let c := mkCIdent cls
  let law := mkCIdent (cls ++ `Law)
  let toM := mkCIdent (cls ++ `toModel)
  let ofM := mkCIdent (cls ++ `ofModel)
  let toOf := mkCIdent (cls ++ `toModel_ofModel)
  let hom := mkCIdent (cls ++ `Hom)
  let tm := mkCIdent (cls ++ `Term)
  let der := mkCIdent (cls ++ `Derives)
  let ev := mkCIdent (cls ++ `evalTerm)
  let name := cls ++ `Free
  let freeId := mkIdent name
  let instId := mkIdent (cls ++ `instFree)
  let genId := mkIdent (name ++ `gen)
  let projId := mkIdent (name ++ `ofTerm)
  let liftId := mkIdent (name ++ `lift)
  let mapId := mkIdent (name ++ `map)
  let objId := mkIdent (name ++ `algebra)
  elabCommand (← `(abbrev $freeId:ident ($X:ident : Type _) := UniversalAlgebra.Free $law $X))
  let fr := mkCIdent name
  elabCommand (← `(instance $instId:ident ($X:ident : Type _) : $c ($fr $X) :=
    $ofM (UniversalAlgebra.Free.model $law $X)))
  elabCommand (← `(def $genId:ident {$X:ident : Type _} (x : $X) : $fr $X :=
    UniversalAlgebra.Free.gen $law x))
  elabCommand (← `(def $projId:ident {$X:ident : Type _} (p : $tm $X) : $fr $X :=
    UniversalAlgebra.Free.ofTerm $law p))
  elabCommand (← `(def $liftId:ident {$X:ident : Type _} {$A:ident : Type _} [a : $c $A] (ρ : $X → $A) :
      $hom ($fr $X) $A :=
    UniversalAlgebra.Hom.reindex (UniversalAlgebra.Free.lift ($toM a) ρ) ($toOf _) rfl))
  elabCommand (← `(def $mapId:ident {$X:ident : Type _} {$Y:ident : Type _} (f : $X → $Y) :
      $hom ($fr $X) ($fr $Y) :=
    UniversalAlgebra.Hom.reindex (UniversalAlgebra.Free.map $law f) ($toOf _) ($toOf _)))
  elabCommand (← `(abbrev $objId:ident ($X:ident : Type _) := UniversalAlgebra.Free.algebra $law $X))
  let gen := mkCIdent (name ++ `gen)
  let pr := mkCIdent (name ++ `ofTerm)
  let lift := mkCIdent (name ++ `lift)
  let mapFn := mkCIdent (name ++ `map)
  let equality := mkIdent (name ++ `ofTerm_eq)
  let semantic := mkIdent (name ++ `ofTerm_eq_iff_entails)
  let ent := mkCIdent (cls ++ `Entails)
  let iffThm := mkCIdent (cls ++ `derives_iff_entails)
  let subst := mkIdent (name ++ `ofTerm_subst)
  let evalGen := mkIdent (name ++ `eval_gen)
  let inj := mkIdent (name ++ `gen_injective)
  let beta := mkIdent (name ++ `lift_gen)
  let evalId := mkIdent (name ++ `lift_ofTerm)
  let extId := mkIdent (name ++ `hom_ext)
  let unique := mkIdent (name ++ `lift_unique)
  let mapGen := mkIdent (name ++ `map_gen)
  elabCommand (← `(theorem $equality:ident {$X:ident : Type _} {p q : $tm $X} :
      $pr p = $pr q ↔ $der p q := UniversalAlgebra.Free.ofTerm_eq $law))
  elabCommand (← `(theorem $semantic:ident {$X:ident : Type _} {p q : $tm $X} :
      $pr p = $pr q ↔ $ent p q := (UniversalAlgebra.Free.ofTerm_eq $law).trans $iffThm))
  elabCommand (← `(theorem $subst:ident {$X:ident : Type _} {$Y:ident : Type _} (σ : $X → $tm $Y) (p : $tm $X) :
      $pr (UniversalAlgebra.TermOn.subst σ p) = $lift ($pr ∘ σ) ($pr p) :=
    UniversalAlgebra.Free.ofTerm_subst_of_eq ($toOf (UniversalAlgebra.Free.model $law $Y)) σ p))
  elabCommand (← `(theorem $evalGen:ident {$X:ident : Type _} (p : $tm $X) :
      $ev $gen p = $pr p :=
    UniversalAlgebra.Free.eval_gen_of_eq ($toOf (UniversalAlgebra.Free.model $law $X)) p))
  elabCommand (← `(theorem $inj:ident {$X:ident : Type _} [DecidableEq $X] {$A:ident : Type _} [a : $c $A]
      {p q : $A} (hne : p ≠ q) ⦃x y : $X⦄ (h : $gen x = $gen y) : x = y :=
    UniversalAlgebra.Free.gen_injective ($toM a) hne h))
  elabCommand (← `(@[simp] theorem $beta:ident {$X:ident : Type _} {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (x : $X) : $lift ρ ($gen x) = ρ x := rfl))
  elabCommand (← `(@[simp] theorem $evalId:ident {$X:ident : Type _} {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (p : $tm $X) : $lift ρ ($pr p) = $ev ρ p := rfl))
  elabCommand (← `(@[simp] theorem $mapGen:ident {$X:ident : Type _} {$Y:ident : Type _}
      (f : $X → $Y) (x : $X) : $mapFn f ($gen x) = $gen (f x) := rfl))
  elabCommand (← `(theorem $extId:ident {$X:ident : Type _} {$A:ident : Type _} [$c $A]
      {f g : $hom ($fr $X) $A} (h : ∀ x, f ($gen x) = g ($gen x)) :
      f = g := UniversalAlgebra.Free.hom_ext_of_eq ($toOf (UniversalAlgebra.Free.model $law $X)) h))
  let ext := mkCIdent (name ++ `hom_ext)
  elabCommand (← `(theorem $unique:ident {$X:ident : Type _} {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (f : $hom ($fr $X) $A) (h : ∀ x, f ($gen x) = ρ x) :
      f = $lift ρ := $ext h))

-- A term constructor, its evaluation and quotient rules, and the matching
-- congruence rule all come from the same operation, including inherited ones.
private def termOperation (cls : Name) (op : Op) : CommandElabM Unit := do
  let X := mkIdent `X
  let A := mkIdent `A
  let tm := mkCIdent (cls ++ `Term)
  let c := mkCIdent cls
  let fr := mkCIdent (cls ++ `Free)
  let inst := mkCIdent (cls ++ `instFree)
  let pr := mkCIdent (cls ++ `Free.ofTerm)
  let ev := mkCIdent (cls ++ `evalTerm)
  let der := mkCIdent (cls ++ `Derives)
  let law := mkCIdent (cls ++ `Law)
  let fld := mkIdent (cls ++ `Term ++ op.field)
  let sym := mkCIdent (cls ++ `Sym ++ op.field)
  let xs := vars "x" op.arity
  let params ← xs.mapM fun x => `(bracketedBinder| ($x:ident : $tm $X))
  let v ← pack xs
  elabCommand (← `(abbrev $fld:ident {$X:ident : Type _} $params:bracketedBinder* :
      $tm $X := UniversalAlgebra.TermOn.app $sym $v))
  let fn := mkCIdent (cls ++ `Term ++ op.field)
  let valName := mkIdent (cls ++ Name.mkSimple ("eval_" ++ op.field.toString))
  let prName := mkIdent (cls ++ `Free ++ Name.mkSimple ("ofTerm_" ++ op.field.toString))
  let valArgs ← xs.mapM fun x => `($ev ρ $x)
  let value ← applyOp op (← `($A)) (← `(a)) valArgs
  let prArgs ← xs.mapM fun x => `($pr $x)
  let quot ← applyOp op (← `($fr $X)) (← `($inst $X)) prArgs
  elabCommand (← `(theorem $valName:ident {$X:ident : Type _} {$A:ident : Type _} [a : $c $A] (ρ : $X → $A)
      $params:bracketedBinder* : $ev ρ (@$fn $X $xs*) = $value := rfl))
  elabCommand (← `(theorem $prName:ident {$X:ident : Type _} $params:bracketedBinder* :
      $pr (@$fn $X $xs*) = $quot := rfl))
  if op.arity == 0 then return
  let ys := vars "y" op.arity
  let hs := vars "h" op.arity
  let implicitArgs ← (xs ++ ys).mapM fun x => `(bracketedBinder| {$x:ident : $tm $X})
  let mut pointwise ← `(UniversalAlgebra.rel_nil (UniversalAlgebra.Derives $law))
  let mut proofs := #[]
  for i in (Array.range op.arity).reverse do
    let x := xs[i]!
    let y := ys[i]!
    let h := hs[i]!
    proofs := proofs.push (← `(bracketedBinder| ($h:ident : $der $x $y)))
    pointwise ← `(UniversalAlgebra.rel_cons $h $pointwise)
  let args := implicitArgs ++ proofs.reverse
  let name := mkIdent (cls ++ `Derives ++ Name.mkSimple ("congr_" ++ op.field.toString))
  elabCommand (← `(theorem $name:ident {$X:ident : Type _} $args:bracketedBinder* :
      $der (@$fn $X $xs*) (@$fn $X $ys*) :=
      UniversalAlgebra.Derives.congr $sym $pointwise))

private partial def syntaxTerm (cls : Name) (xs : Array Ident) (t : Tree) :
    CommandElabM Lean.Term := do
  let X := mkIdent `X
  match t with
  | .var i => return ⟨xs[i]!.raw⟩
  | .app field args =>
    let sub ← args.mapM (syntaxTerm cls xs)
    let ctor := mkCIdent (cls ++ `Term ++ field)
    `(@$ctor $X $sub*)

private def axiomRule (cls : Name) (rule : Law) : CommandElabM Unit := do
  let X := mkIdent `X
  let tm := mkCIdent (cls ++ `Term)
  let der := mkCIdent (cls ++ `Derives)
  let ax := mkCIdent (cls ++ `Law ++ rule.field)
  let name := mkIdent (cls ++ `Derives ++ rule.field)
  let xs := vars "x" rule.arity
  let args ← xs.mapM fun x => `(bracketedBinder| ($x:ident : $tm $X))
  let sub ← pack xs
  let n : Lean.Term := ⟨Syntax.mkNumLit (toString rule.arity)⟩
  let lhs ← syntaxTerm cls xs rule.lhs
  let rhs ← syntaxTerm cls xs rule.rhs
  elabCommand (← `(theorem $name:ident {$X:ident : Type _} $args:bracketedBinder* :
      $der $lhs $rhs := by
    have h := UniversalAlgebra.Derives.axiom_ $ax (show Fin $n → $tm $X from $sub)
    simp only [UniversalAlgebra.Term.instantiate, UniversalAlgebra.eval, UniversalAlgebra.TermOn.eval, UniversalAlgebra.Term.var, UniversalAlgebra.Term.app,
      UniversalAlgebra.eval_cons, UniversalAlgebra.eval_nil] at h
    exact h))

def deriveFree (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let X := mkIdent `X
  termAliases cls
  freeMaps cls
  if !p.ops.any (fun op => op.field == `var) then
    let tm := mkCIdent (cls ++ `Term)
    let varId := mkIdent (cls ++ `Term.var)
    elabCommand (← `(abbrev $varId:ident {$X:ident : Type _} (x : $X) : $tm $X :=
      UniversalAlgebra.TermOn.var x))
  for op in p.ops do termOperation cls op
  for rule in p.laws do axiomRule cls rule

end UniversalAlgebra.Automation
