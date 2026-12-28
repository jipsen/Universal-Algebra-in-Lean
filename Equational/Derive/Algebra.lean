import Equational.Derive.Reflect
import Equational.Basic.Bridge
import Equational.Morphism.Category
import Equational.Congruence.Quotient

/-!
# The class-facing API for morphisms, congruences, quotients and categories

All generated types specialize the generic constructions. Constructors and
lemmas expose the curried operations from the original class declaration.
-/

namespace Equational

-- Convert a list of component proofs into pointwise relatedness of two tuples.
theorem rel_nil {A : Type u} (R : A → A → Prop) :
    ∀ i, R (nil i) (nil i) := fun i => nomatch i

theorem rel_cons {A : Type u} {R : A → A → Prop} {n : Nat}
    {x y : A} {xs ys : Fin n → A} (h : R x y) (hs : ∀ i, R (xs i) (ys i)) :
    ∀ i, R (cons x xs i) (cons y ys i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact hs j

namespace Automation
open Lean Elab Command Parser.Term Reflect

private def num (i : Nat) : Lean.Term := ⟨Syntax.mkNumLit (toString i)⟩

def vars (prefixName : String) (n : Nat) : Array Ident :=
  (Array.range n).map fun i => mkIdent (.mkSimple s!"{prefixName}{i}")

def pack (xs : Array Ident) : CommandElabM Lean.Term := do
  let mut t ← `(Equational.nil)
  for x in xs.reverse do t ← `(Equational.cons $x $t)
  return t

def applyOp (op : Op) (carrier inst : Lean.Term) (xs : Array Lean.Term) :
    CommandElabM Lean.Term := do
  let mut parent := inst
  for proj in op.path do parent ← `(@$(mkCIdent proj) $carrier $parent)
  `(@$(mkCIdent op.proj) $carrier $parent $xs*)

private def aliases (cls : Name) : CommandElabM Unit := do
  let c := mkCIdent cls
  let toM := mkCIdent (cls ++ `toModel)
  let law := mkCIdent (cls ++ `Law)
  let hom := mkIdent (cls ++ `Hom)
  let hc := mkIdent (cls ++ `HomClass)
  let con := mkIdent (cls ++ `Con)
  let alg := mkIdent (cls ++ `Alg)
  let cat := mkIdent (cls ++ `category)
  let ofId := mkIdent (cls ++ `of)
  elabCommand (← `(abbrev $hom:ident (A : Type _) (B : Type _) [a : $c A] [b : $c B] :=
      Equational.Hom ($toM a) ($toM b)))
  elabCommand (← `(abbrev $hc:ident (F : Type _) (A : Type _) (B : Type _)
      [a : $c A] [b : $c B] [CoeFun F (fun _ => A → B)] :=
      Equational.HomClass F ($toM a) ($toM b)))
  elabCommand (← `(abbrev $con:ident (A : Type _) [a : $c A] :=
      Equational.Congruence ($toM a)))
  elabCommand (← `(abbrev $alg:ident := Equational.Algebra $law))
  elabCommand (← `(abbrev $cat:ident := Equational.Algebra.category $law))
  elabCommand (← `(def $ofId:ident (A : Type _) [a : $c A] :
      Equational.Algebra $law := ⟨A, $toM a⟩))

private def homs (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let c := mkCIdent cls
  let toM := mkCIdent (cls ++ `toModel)
  let toOps := mkCIdent (cls ++ `toOps)
  let hom := mkCIdent (cls ++ `Hom)
  let hc := mkCIdent (cls ++ `HomClass)
  let homMk := mkIdent (cls ++ `Hom.mk)
  let hcMk := mkIdent (cls ++ `HomClass.mk)
  let hcTo := mkIdent (cls ++ `HomClass.toHom)
  let mut args := #[]
  let mut familyArgs := #[]
  let mut familyMaps := #[]
  let mut cases := #[]
  for op in p.ops do
    let mapName := Name.mkSimple ("map_" ++ op.field.toString)
    let mapId := mkIdent mapName
    let xs := vars "x" op.arity
    let xTerms := xs.map (fun x => (⟨x.raw⟩ : Lean.Term))
    let yTerms ← xs.mapM fun x => `(f $x)
    let lhs ← applyOp op (← `(A)) (← `(a)) xTerms
    let rhs ← applyOp op (← `(B)) (← `(b)) yTerms
    let eq ← `(f $lhs = $rhs)
    let binders ← xs.mapM fun x => `(bracketedBinder| ($x:ident : A))
    let law ← if xs.isEmpty then pure eq else `(∀ $binders:bracketedBinder*, $eq)
    args := args.push (← `(bracketedBinder| ($mapId:ident : $law)))
    familyArgs := familyArgs.push (← `(bracketedBinder| ($mapId:ident : ∀ f : F, $law)))
    familyMaps := familyMaps.push (← `($mapId f))
    let entries ← (Array.range op.arity).mapM fun j => `(_xs $(num j))
    cases := cases.push (← `(fun _xs => $mapId $entries*))
    let sym := mkCIdent (cls ++ `Sym ++ op.field)
    let bundleLaw := mkIdent (cls ++ `Hom ++ mapName)
    let familyLaw := mkIdent (cls ++ `HomClass ++ mapName)
    let v ← pack xs
    elabCommand (← `(theorem $bundleLaw:ident {A : Type _} {B : Type _}
        [a : $c A] [b : $c B] (f : $hom A B) $binders:bracketedBinder* :
        $eq := Equational.Hom.map_op f $sym $v))
    elabCommand (← `(theorem $familyLaw:ident {F : Type _} {A : Type _} {B : Type _}
        [a : $c A] [b : $c B] [CoeFun F (fun _ => A → B)] [$hc F A B]
        (f : F) $binders:bracketedBinder* : $eq :=
      Equational.HomClass.map_op (a := $toM a) (b := $toM b) f $sym $v))
  let recId := mkCIdent (cls ++ `Sym.casesOn)
  let proof ← if cases.isEmpty then `(fun {_} op => nomatch op)
    else `(fun {n} op => @$recId (fun k s => ∀ xs : Fin k → A,
      f (@Equational.Ops.act _ A ($toOps a) _ s xs) =
      @Equational.Ops.act _ B ($toOps b) _ s (f ∘ xs)) n op $cases*)
  elabCommand (← `(def $homMk:ident {A : Type _} {B : Type _} [a : $c A] [b : $c B]
      (f : A → B) $args:bracketedBinder* : $hom A B := ⟨f, $proof⟩))
  let mk := mkCIdent (cls ++ `Hom.mk)
  elabCommand (← `(abbrev $hcMk:ident {F : Type _} {A : Type _} {B : Type _}
      [a : $c A] [b : $c B] [CoeFun F (fun _ => A → B)]
      $familyArgs:bracketedBinder* : $hc F A B where
    map_op f := Equational.Hom.map_op (@$mk A B a b (fun x => f x) $familyMaps*)))
  elabCommand (← `(def $hcTo:ident {F : Type _} {A : Type _} {B : Type _}
      [a : $c A] [b : $c B] [CoeFun F (fun _ => A → B)] [$hc F A B] (f : F) :
      $hom A B := Equational.HomClass.toHom f))

private def congruences (cls : Name) (p : Presentation) : CommandElabM Unit := do
  let c := mkCIdent cls
  let con := mkCIdent (cls ++ `Con)
  let toM := mkCIdent (cls ++ `toModel)
  let toOps := mkCIdent (cls ++ `toOps)
  let mk := mkIdent (cls ++ `Con.mk)
  let mut args := #[]
  let mut cases := #[]
  for op in p.ops do
    let xs := vars "x" op.arity
    let ys := vars "y" op.arity
    let hs := vars "h" op.arity
    let lhs ← applyOp op (← `(A)) (← `(a)) (xs.map fun x => ⟨x.raw⟩)
    let rhs ← applyOp op (← `(A)) (← `(a)) (ys.map fun y => ⟨y.raw⟩)
    let field := Name.mkSimple ("compat_" ++ op.field.toString)
    let name := mkIdent field
    let thm := mkIdent (cls ++ `Con ++ field)
    let mut pointwise ← `(Equational.rel_nil θ.r)
    let mut premises := #[]
    let mut law ← `(s.r $lhs $rhs)
    for i in (Array.range op.arity).reverse do
      let x := xs[i]!
      let y := ys[i]!
      let h := hs[i]!
      pointwise ← `(Equational.rel_cons $h $pointwise)
      premises := premises.push (← `(bracketedBinder| ($h:ident : θ.r $x $y)))
      law ← `(s.r $x $y → $law)
    let points ← (xs ++ ys).mapM fun x => `(bracketedBinder| ($x:ident : A))
    let params ← (xs ++ ys).mapM fun x => `(bracketedBinder| {$x:ident : A})
    let parameters := params ++ premises.reverse
    let sym := mkCIdent (cls ++ `Sym ++ op.field)
    let vx ← pack xs
    let vy ← pack ys
    elabCommand (← `(theorem $thm:ident {A : Type _} [a : $c A] (θ : $con A)
        $parameters:bracketedBinder* : θ.r $lhs $rhs :=
      Equational.Congruence.compatible θ $sym $vx $vy $pointwise))
    if xs.isEmpty then
      cases := cases.push (← `(fun _ _ _ => s.iseqv.refl $lhs))
    else
      args := args.push (← `(bracketedBinder| ($name:ident : ∀ $points:bracketedBinder*, $law)))
      let ix := Array.range op.arity
      let xx ← ix.mapM fun j => `(x $(num j))
      let yy ← ix.mapM fun j => `(y $(num j))
      let hh ← ix.mapM fun j => `(h $(num j))
      cases := cases.push (← `(fun x y h => $name $xx* $yy* $hh*))
  let recId := mkCIdent (cls ++ `Sym.casesOn)
  let proof ← if cases.isEmpty then `(fun {_} op => nomatch op)
    else `(fun {n} op => @$recId (fun k sym => ∀ x y : Fin k → A,
      (∀ i, s.r (x i) (y i)) → s.r (@Equational.Ops.act _ A ($toOps a) _ sym x)
        (@Equational.Ops.act _ A ($toOps a) _ sym y)) n op $cases*)
  elabCommand (← `(def $mk:ident {A : Type _} [a : $c A] (s : Setoid A)
      $args:bracketedBinder* : $con A := ⟨s, $proof⟩))
  let gen := mkIdent (cls ++ `Con.generated)
  elabCommand (← `(def $gen:ident {A : Type _} [a : $c A] (R : A → A → Prop) :
      $con A := Equational.Congruence.generated ($toM a) R))

private def namedMaps (cls : Name) : CommandElabM Unit := do
  let c := mkCIdent cls
  let toM := mkCIdent (cls ++ `toModel)
  let hom := mkCIdent (cls ++ `Hom)
  let con := mkCIdent (cls ++ `Con)
  let idId := mkIdent (cls ++ `Hom.id)
  let compId := mkIdent (cls ++ `Hom.comp)
  let kerId := mkIdent (cls ++ `Hom.ker)
  let extId := mkIdent (cls ++ `Hom.ext)
  let diag := mkIdent (cls ++ `Con.diag)
  let total := mkIdent (cls ++ `Con.total)
  elabCommand (← `(abbrev $idId:ident (A : Type _) [a : $c A] : $hom A A :=
    Equational.Hom.id ($toM a)))
  elabCommand (← `(abbrev $compId:ident {A : Type _} {B : Type _} {D : Type _}
      [$c A] [$c B] [$c D] (g : $hom B D) (f : $hom A B) : $hom A D :=
    Equational.Hom.comp g f))
  elabCommand (← `(abbrev $kerId:ident {A : Type _} {B : Type _}
      [$c A] [$c B] (f : $hom A B) : $con A := Equational.Hom.ker f))
  elabCommand (← `(theorem $extId:ident {A : Type _} {B : Type _}
      [$c A] [$c B] {f g : $hom A B} (h : ∀ x, f x = g x) : f = g :=
    Equational.Hom.ext h))
  elabCommand (← `(abbrev $diag:ident (A : Type _) [a : $c A] : $con A :=
    Equational.Congruence.diag ($toM a)))
  elabCommand (← `(abbrev $total:ident (A : Type _) [a : $c A] : $con A :=
    Equational.Congruence.total ($toM a)))

-- Reindex a map when the class obtained from a model is viewed as a model
-- again. This preserves the underlying function definitionally.
private def algebraMaps (cls : Name) : CommandElabM Unit := do
  let c := mkCIdent cls
  let ofM := mkCIdent (cls ++ `ofModel)
  let toOf := mkCIdent (cls ++ `toModel_ofModel)
  let hom := mkCIdent (cls ++ `Hom)
  let alg := mkCIdent (cls ++ `Alg)
  let algInst := mkIdent (cls ++ `instAlg)
  let outgoing := mkIdent (cls ++ `Alg.toHom)
  let incoming := mkIdent (cls ++ `Alg.ofHom)
  elabCommand (← `(instance $algInst:ident (X : $alg) : $c X.carrier := $ofM X.model))
  elabCommand (← `(def $outgoing:ident {X : $alg} {Y : $alg}
      (f : Equational.Algebra.Hom X Y) : $hom X.carrier Y.carrier :=
    Equational.Hom.reindex f ($toOf X.model) ($toOf Y.model)))
  elabCommand (← `(def $incoming:ident {X : $alg} {Y : $alg}
      (f : $hom X.carrier Y.carrier) : Equational.Algebra.Hom X Y :=
    Equational.Hom.reindex f ($toOf X.model).symm ($toOf Y.model).symm))

private def quotients (cls : Name) : CommandElabM Unit := do
  let c := mkCIdent cls
  let hom := mkCIdent (cls ++ `Hom)
  let con := mkCIdent (cls ++ `Con)
  let ofM := mkCIdent (cls ++ `ofModel)
  let toOf := mkCIdent (cls ++ `toModel_ofModel)
  let q := mkIdent (cls ++ `Quotient)
  let inst := mkIdent (cls ++ `instQuotient)
  let proj := mkIdent (cls ++ `mkQ)
  let lift := mkIdent (cls ++ `lift)
  elabCommand (← `(abbrev $q:ident {A : Type _} [$c A] (θ : $con A) :=
    Equational.Congruence.Quotient θ))
  let quot := mkCIdent (cls ++ `Quotient)
  elabCommand (← `(instance $inst:ident {A : Type _} [$c A] (θ : $con A) :
      $c ($quot θ) := $ofM θ.quotientModel))
  elabCommand (← `(def $proj:ident {A : Type _} [$c A] (θ : $con A) :
      $hom A ($quot θ) :=
    Equational.Hom.reindex θ.mkQ rfl ($toOf θ.quotientModel)))
  let mkQ := mkCIdent (cls ++ `mkQ)
  let onto := mkIdent (cls ++ `mkQ_surjective)
  let iffId := mkIdent (cls ++ `mkQ_eq_mkQ)
  let ker := mkIdent (cls ++ `ker_mkQ)
  elabCommand (← `(theorem $onto:ident {A : Type _} [$c A] (θ : $con A)
      (q : $quot θ) : ∃ x, $mkQ θ x = q := θ.mkQ_surjective q))
  elabCommand (← `(theorem $iffId:ident {A : Type _} [$c A] (θ : $con A)
      {x y : A} : $mkQ θ x = $mkQ θ y ↔ θ.r x y := θ.mkQ_eq_mkQ))
  elabCommand (← `(theorem $ker:ident {A : Type _} [$c A] (θ : $con A) :
      ($mkQ θ).ker = θ := θ.ker_mkQ))
  elabCommand (← `(def $lift:ident {A : Type _} {B : Type _} [$c A] [$c B]
      (θ : $con A) (f : $hom A B) (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) :
      $hom ($quot θ) B :=
    Equational.Hom.reindex (θ.lift f h) ($toOf θ.quotientModel) rfl))
  let descend := mkCIdent (cls ++ `lift)
  let beta := mkIdent (cls ++ `lift_mkQ)
  let triangle := mkIdent (cls ++ `lift_comp_mkQ)
  let unique := mkIdent (cls ++ `lift_unique)
  elabCommand (← `(theorem $beta:ident {A : Type _} {B : Type _} [$c A] [$c B]
      (θ : $con A) (f : $hom A B) (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) (x : A) :
      $descend θ f h ($mkQ θ x) = f x := rfl))
  elabCommand (← `(theorem $triangle:ident {A : Type _} {B : Type _} [$c A] [$c B]
      (θ : $con A) (f : $hom A B) (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) :
      ($descend θ f h).comp ($mkQ θ) = f := Equational.Hom.ext (fun _ => rfl)))
  elabCommand (← `(theorem $unique:ident {A : Type _} {B : Type _} [$c A] [$c B]
      (θ : $con A) (f : $hom A B) (h : ∀ ⦃x y⦄, θ.r x y → f x = f y)
      (g : $hom ($quot θ) B) (e : g.comp ($mkQ θ) = f) :
      g = $descend θ f h := by
    apply Equational.Hom.ext
    intro y
    obtain ⟨x, hx⟩ := θ.mkQ_surjective y
    rw [← hx]
    exact congrArg (fun k : $hom A B => k x) e))


def deriveAlgebra (cls : Name) (p : Presentation) : CommandElabM Unit := do
  aliases cls
  homs cls p
  congruences cls p
  namedMaps cls
  algebraMaps cls
  quotients cls

end Automation
end Equational
