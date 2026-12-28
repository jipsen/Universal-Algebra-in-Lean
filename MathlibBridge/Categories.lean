import UniversalAlgebra.Extension.Canonical
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.BoundedOrder.Basic
import Bridge
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Equivalence

namespace UniversalAlgebra.Horn.Mathlib
open CategoryTheory
universe s r u
variable {L : Signature.{s,r}}
theorem hom_ext {A B : Obj.{s,r,u} L} {f g : Hom A B}
    (h : ∀ x, f x = g x) : f = g := by
  have e : f.toFun = g.toFun := funext h
  rcases f with ⟨⟨_,_⟩,_⟩
  rcases g with ⟨⟨_,_⟩,_⟩
  cases e; rfl

instance structures : Category.{u} (Obj.{s,r,u} L) where
  Hom := Horn.Hom
  id := Hom.identity
  comp f g := g.comp f

def carrier (L : Signature.{s,r}) : Obj.{s,r,u} L ⥤ Type u where
  obj A := A
  map f := TypeCat.ofHom f.toFun
instance (L : Signature.{s,r}) : (carrier.{s,r,u} L).Faithful where
  map_injective h := hom_ext fun x => congrArg (fun f => f x) h

theorem mono_of_embedding {A B : Obj.{s,r,u} L} (f : Hom A B) (h : f.Embeds) :
    Mono (show A ⟶ B from f) where
  right_cancellation _ _ e := hom_ext fun x => h.1 (congrArg (fun t => t.toFun x) e)
theorem epi_of_onto {A B : Obj.{s,r,u} L} (f : Hom A B) (h : f.Onto) :
    Epi (show A ⟶ B from f) where
  left_cancellation g k e := by
    apply hom_ext
    intro y
    obtain ⟨x,rfl⟩ := h y
    exact congrArg (fun t => t.toFun x) e

structure FO (M : FirstOrder.Language.{s,r}) where
  space : Type u
  str : M.Structure space
attribute [instance] FO.str
variable {M : FirstOrder.Language.{s,r}}
instance firstOrder : Category.{u} (FO.{s,r,u} M) where
  Hom A B := M.Hom A.space B.space
  id A := FirstOrder.Language.Hom.id M A.space
  comp f g := g.comp f

def forward (L : Signature.{s,r}) : Obj.{s,r,u} L ⥤ FO.{s,r,u} (language L) where
  obj A := ⟨A,toFO A⟩
  map f := foHom f

def backward (L : Signature.{s,r}) : FO.{s,r,u} (language L) ⥤ Obj.{s,r,u} L where
  obj A := fromFO _ A.space A.str
  map f := hornHom (M := language L) f

def equivalence (L : Signature.{s,r}) : Obj.{s,r,u} L ≌ FO.{s,r,u} (language L) :=
  CategoryTheory.Equivalence.mk (forward L) (backward L)
    (NatIso.ofComponents (fun A => Iso.refl A) (by intros; rfl))
    (NatIso.ofComponents (fun A => Iso.refl A) (by intros; rfl))

structure Model (T : Universal L) where
  obj : Obj.{s,r,u} L
  valid : T.Models obj
variable (T : Universal L)
instance modelsCat : Category.{u} (Model.{s,r,u} T) where
  Hom A B := Hom A.obj B.obj
  id A := Hom.identity A.obj
  comp f g := g.comp f
def inclusion : Model.{s,r,u} T ⥤ Obj.{s,r,u} L where
  obj := Model.obj
  map f := f
instance : (inclusion.{s,r,u} T).Full where
  map_surjective f := ⟨f,rfl⟩
instance : (inclusion.{s,r,u} T).Faithful where
  map_injective h := h

structure FOModel (T : Universal L) where
  obj : FO.{s,r,u} (language L)
  valid : (foTheory T).Model obj.space
instance foModelsCat : Category.{u} (FOModel.{s,r,u} T) where
  Hom A B := (language L).Hom A.obj.space B.obj.space
  id A := FirstOrder.Language.Hom.id _ A.obj.space
  comp f g := g.comp f
def translate : Model.{s,r,u} T ⥤ FOModel.{s,r,u} T where
  obj A := ⟨⟨A.obj,toFO A.obj⟩,(theory_correct A.obj T).mpr A.valid⟩
  map f := foHom f
def recover : FOModel.{s,r,u} T ⥤ Model.{s,r,u} T where
  obj A := ⟨fromFO _ A.obj.space A.obj.str,
    (theory_correct (fromFO _ A.obj.space A.obj.str) T).mp A.valid⟩
  map f := hornHom (M := language L) f
def modelEquivalence : Model.{s,r,u} T ≌ FOModel.{s,r,u} T :=
  CategoryTheory.Equivalence.mk (translate T) (recover T)
    (NatIso.ofComponents (fun A => Iso.refl A) (by intros; rfl))
    (NatIso.ofComponents (fun A => Iso.refl A) (by intros; rfl))

abbrev ofBounded (X : Type u) [Lattice X] [BoundedOrder X] : Horn.Bounded X where
  le := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  anti := le_antisymm
  top := ⊤
  bot := ⊥
  meet := (· ⊓ ·)
  join := (· ⊔ ·)
  hi := fun _ => le_top
  lo := fun _ => bot_le
  glb _ _ _ := le_inf_iff
  lub _ _ _ := sup_le_iff

/-- Explicit to avoid diamonds with a pre-existing lattice instance. -/
abbrev toComplete (X : Type u) [LE X] [CompleteOrder X] : CompleteLattice X :=
  letI : PartialOrder X := {
    le_refl := CompleteOrder.refl
    le_trans := fun _ _ _ => CompleteOrder.trans
    le_antisymm := fun _ _ => CompleteOrder.antisymm }
  letI : InfSet X := ⟨fun s => CompleteOrder.infimum (· ∈ s)⟩
  completeLatticeOfInf X fun _ =>
    ⟨fun _ k => CompleteOrder.lower k,fun _ h => CompleteOrder.greatest fun _ k => h k⟩

example (X : Type u) [Lattice X] [BoundedOrder X] :
    CompleteLattice (ofBounded X).Canonical := toComplete _
example {X : Type u} (P : ResiduatedPomonoid X) :
    CompleteLattice (MacNeille.Cut P) := toComplete _
end UniversalAlgebra.Horn.Mathlib
