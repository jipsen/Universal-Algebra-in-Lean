import UniversalAlgebra.Basic.Core

/-!
# Homomorphisms between models

The models are parameters, so the domain and codomain can have different
interpretations on the very same carrier. Homomorphisms are callable.
-/

namespace UniversalAlgebra
universe s u v w z
variable {S : Nat → Type s} {T : Theory S}
  {A : Type u} {B : Type v} {C : Type w} {D : Type z}

structure Hom (a : Model T A) (b : Model T B) where
  toFun : A → B
  map_op : @Preserves A B S a.ops b.ops toFun

namespace Hom
variable {a : Model T A} {b : Model T B} {c : Model T C} {d : Model T D}

instance : CoeFun (Hom a b) (fun _ => A → B) := ⟨Hom.toFun⟩

theorem ext {f g : Hom a b} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def id (a : Model T A) : Hom a a := ⟨fun x => x, fun {_} _ _ => rfl⟩

def comp (g : Hom b c) (f : Hom a b) : Hom a c where
  toFun x := g (f x)
  map_op := fun {_} op xs =>
    (congrArg g.toFun (f.map_op op xs)).trans (g.map_op op (f.toFun ∘ xs))

@[simp] theorem id_apply (x : A) : id a x = x := rfl
@[simp] theorem comp_apply (g : Hom b c) (f : Hom a b) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp] theorem id_comp (f : Hom a b) : (id b).comp f = f := rfl
@[simp] theorem comp_id (f : Hom a b) : f.comp (id a) = f := rfl
theorem comp_assoc (h : Hom c d) (g : Hom b c) (f : Hom a b) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

theorem map_term (f : Hom a b) {n : Nat} (ρ : Fin n → A) (t : Term S n) :
    f (@eval S n A a.ops ρ t) = @eval S n B b.ops (f.toFun ∘ ρ) t :=
  @map_eval S n A B a.ops b.ops f.toFun f.map_op ρ t

end Hom
end UniversalAlgebra

namespace UniversalAlgebra
universe s u v w
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {B : Type v}
  {a : Model T A} {b : Model T B}

/-- Transport only the proof of preservation so the underlying function
still reduces by definition. This matters for quotient projections and lifts. -/
def Hom.reindex (f : Hom a b) {a' : Model T A} {b' : Model T B}
    (ha : a' = a) (hb : b' = b) : Hom a' b' where
  toFun := f.toFun
  map_op := by rw [ha, hb]; exact f.map_op

/-- A class of maps preserving all the operations of two fixed models. -/
class HomClass (F : Type w) (a : Model T A) (b : Model T B)
    [CoeFun F (fun _ => A → B)] : Prop where
  map_op (f : F) : @Preserves A B S a.ops b.ops (fun x => f x)

instance : HomClass (Hom a b) a b where
  map_op f := f.map_op

/-- Bundle a map from any admissible family. -/
def HomClass.toHom {F : Type w} [CoeFun F (fun _ => A → B)] [HomClass F a b]
    (f : F) : Hom a b :=
  ⟨fun x => f x, HomClass.map_op (a := a) (b := b) f⟩

end UniversalAlgebra
