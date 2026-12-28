import UniversalAlgebra.Free.Presentation
import UniversalAlgebra.Derive.Algebra

/-!
# Class-facing presentations

A presentation may refer to any pairs of terms over a chosen generator type.
It uses the same homomorphism type as the free construction.
-/

namespace UniversalAlgebra

theorem Presented.hom_ext_of_eq {S : Nat → Type s} {T : Theory S} {X : Type u} {A : Type v}
    {R : TermOn S X → TermOn S X → Prop}
    {a : Model T (Presented T R)} (e : a = Presented.model T R)
    {b : Model T A} {f g : Hom a b} (h : ∀ x, f (Presented.gen T R x) = g (Presented.gen T R x)) :
    f = g := by
  subst a
  exact Presented.hom_ext h

namespace Automation
open Lean Elab Command

def derivePresented (cls : Name) : CommandElabM Unit := do
  let X := mkIdent `X
  let A := mkIdent `A
  let R := mkIdent `R
  let c := mkCIdent cls
  let law := mkCIdent (cls ++ `Law)
  let toM := mkCIdent (cls ++ `toModel)
  let ofM := mkCIdent (cls ++ `ofModel)
  let toOf := mkCIdent (cls ++ `toModel_ofModel)
  let hom := mkCIdent (cls ++ `Hom)
  let tm := mkCIdent (cls ++ `Term)
  let ev := mkCIdent (cls ++ `evalTerm)
  let name := cls ++ `Presented
  let id := mkIdent name
  let inst := mkIdent (cls ++ `instPresented)
  let genId := mkIdent (name ++ `gen)
  let ofId := mkIdent (name ++ `ofTerm)
  let liftId := mkIdent (name ++ `lift)
  let resId := mkIdent (name ++ `Respects)
  let rel := mkIdent (name ++ `rel)
  let beta := mkIdent (name ++ `lift_gen)
  let evId := mkIdent (name ++ `lift_ofTerm)
  let extId := mkIdent (name ++ `hom_ext)
  let unique := mkIdent (name ++ `lift_unique)
  let relType ← `($tm $X → $tm $X → Prop)
  elabCommand (← `(abbrev $id:ident {$X:ident : Type _} ($R:ident : $relType) := UniversalAlgebra.Presented $law $R))
  let carrier := mkCIdent name
  elabCommand (← `(instance $inst:ident {$X:ident : Type _} ($R:ident : $relType) : $c ($carrier $R) :=
    $ofM (UniversalAlgebra.Presented.model $law $R)))
  elabCommand (← `(def $genId:ident {$X:ident : Type _} ($R:ident : $relType) (x : $X) : $carrier $R :=
    UniversalAlgebra.Presented.gen $law $R x))
  elabCommand (← `(def $ofId:ident {$X:ident : Type _} ($R:ident : $relType) (p : $tm $X) : $carrier $R :=
    UniversalAlgebra.Presented.ofTerm $law $R p))
  elabCommand (← `(abbrev $resId:ident {$X:ident : Type _} ($R:ident : $relType)
      {$A:ident : Type _} [a : $c $A] (ρ : $X → $A) := UniversalAlgebra.Presented.Respects $R ($toM a) ρ))
  let respects := mkCIdent (name ++ `Respects)
  let gen := mkCIdent (name ++ `gen)
  let pr := mkCIdent (name ++ `ofTerm)
  elabCommand (← `(theorem $rel:ident {$X:ident : Type _} {$R:ident : $relType} {p q : $tm $X}
      (h : $R p q) : $pr $R p = $pr $R q := UniversalAlgebra.Presented.rel $law h))
  elabCommand (← `(def $liftId:ident {$X:ident : Type _} ($R:ident : $relType) {$A:ident : Type _} [a : $c $A]
      (ρ : $X → $A) (h : $respects $R ρ) : $hom ($carrier $R) $A :=
    UniversalAlgebra.Hom.reindex (UniversalAlgebra.Presented.lift $R ($toM a) ρ h) ($toOf _) rfl))
  let lift := mkCIdent (name ++ `lift)
  elabCommand (← `(@[simp] theorem $beta:ident {$X:ident : Type _} ($R:ident : $relType) {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (h : $respects $R ρ) (x : $X) : $lift $R ρ h ($gen $R x) = ρ x := rfl))
  elabCommand (← `(@[simp] theorem $evId:ident {$X:ident : Type _} ($R:ident : $relType) {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (h : $respects $R ρ) (p : $tm $X) :
      $lift $R ρ h ($pr $R p) = $ev ρ p := rfl))
  elabCommand (← `(theorem $extId:ident {$X:ident : Type _} {$R:ident : $relType} {$A:ident : Type _} [$c $A]
      {f g : $hom ($carrier $R) $A} (h : ∀ x, f ($gen $R x) = g ($gen $R x)) :
      f = g := UniversalAlgebra.Presented.hom_ext_of_eq
        ($toOf (UniversalAlgebra.Presented.model $law $R)) h))
  let ext := mkCIdent (name ++ `hom_ext)
  elabCommand (← `(theorem $unique:ident {$X:ident : Type _} ($R:ident : $relType) {$A:ident : Type _} [$c $A]
      (ρ : $X → $A) (h : $respects $R ρ) (f : $hom ($carrier $R) $A)
      (hf : ∀ x, f ($gen $R x) = ρ x) : f = $lift $R ρ h := $ext hf))

end Automation
end UniversalAlgebra
