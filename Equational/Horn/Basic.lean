import Equational.Quasi

namespace Equational.Horn
universe s r u v w
structure Signature where
  Func : Nat → Type s
  Rel : Nat → Type r

def algebraic (S : Nat → Type s) : Signature.{s,0} := ⟨S,fun _ => Empty⟩

structure Obj (L : Signature.{s,r}) where
  alg : Algebra.{s,u} (Free.noLaws L.Func)
  rel : ∀ {n}, L.Rel n → (Fin n → alg.carrier) → Prop
instance {L : Signature.{s,r}} : CoeSort (Obj.{s,r,u} L) (Type u) := ⟨fun A => A.alg.carrier⟩
variable {L : Signature.{s,r}} {X : Type u} {Y : Type v} {Z : Type w}
  {A : Obj.{s,r,u} L} {B : Obj.{s,r,v} L} {C : Obj.{s,r,w} L} {n : Nat}

abbrev Obj.ops (A : Obj L) := A.alg.model.ops
abbrev Obj.act (A : Obj L) := @Ops.act L.Func A A.ops
abbrev Obj.eval (A : Obj L) {m} := @Equational.eval L.Func m A A.ops

def ofAlgebra {S : Nat → Type s} (D : Algebra.{s,u} (Free.noLaws S)) :
    Obj (algebraic S) := ⟨D,fun {_} p => nomatch p⟩

inductive Fact (L : Signature.{s,r}) (X : Type u) where
  | eq (x y : X)
  | rel {k} (p : L.Rel k) (args : Fin k → X)

def Fact.map (f : X → Y) : Fact L X → Fact L Y
  | .eq x y => .eq (f x) (f y)
  | .rel p t => .rel p (f ∘ t)

@[simp] theorem Fact.map_map (f : X → Y) (g : Y → Z) (a : Fact L X) :
    (a.map f).map g = a.map (g ∘ f) := by cases a <;> rfl
@[simp] theorem Fact.map_id (a : Fact L X) : a.map id = a := by cases a <;> rfl

abbrev Atom (L : Signature) (n : Nat) := Fact L (Term L.Func n)
def Obj.trueAt (A : Obj L) : Fact L A → Prop
  | .eq x y => x = y
  | .rel p t => A.rel p t

abbrev Sat (A : Obj L) (ρ : Fin n → A) (a : Atom L n) := A.trueAt (a.map (A.eval ρ))

structure Clause (L : Signature) where
  n : Nat
  premises : List (Atom L n)
  goal : Atom L n

abbrev Theory (L : Signature) := Clause L → Prop
def Holds (A : Obj L) (c : Clause L) :=
  ∀ ρ : Fin c.n → A, (∀ a ∈ c.premises, Sat A ρ a) → Sat A ρ c.goal
def Models (T : Theory L) (A : Obj L) := ∀ c, T c → Holds A c

structure Hom (A : Obj.{s,r,u} L) (B : Obj.{s,r,v} L) extends Algebra.Hom A.alg B.alg where
  preserve : ∀ {k} (p : L.Rel k) (t : Fin k → A), A.rel p t → B.rel p (toFun ∘ t)
instance : CoeFun (Hom A B) (fun _ => A → B) := ⟨fun f => f.toFun⟩

namespace Hom
def Strong (f : Hom A B) :=
  ∀ {k} (p : L.Rel k) (t : Fin k → A), B.rel p (f.toFun ∘ t) → A.rel p t
def Embeds (f : Hom A B) := (∀ ⦃x y⦄, f x = f y → x = y) ∧ f.Strong
def Onto (f : Hom A B) := ∀ y, ∃ x, f x = y
def Reflects (f : Hom A B) := ∀ a : Fact L A, B.trueAt (a.map f.toFun) → A.trueAt a
theorem embeds_iff (f : Hom A B) : f.Embeds ↔ f.Reflects := by
  constructor
  · rintro ⟨i,g⟩ (⟨x,y⟩|⟨p,t⟩)
    · exact @i x y
    · exact g p t
  · exact fun k => ⟨fun x y => k (.eq x y),fun {_} p t => k (.rel p t)⟩

def identity (A : Obj L) : Hom A A := ⟨Equational.Hom.id _,fun {_} _ _ h => h⟩
def comp (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.toHom.comp f.toHom,fun {_} p t h => g.preserve p _ (f.preserve p t h)⟩

theorem push (f : Hom A B) {a : Fact L A} (h : A.trueAt a) :
    B.trueAt (a.map f.toFun) := by
  cases a with
  | eq => exact congrArg f.toFun h
  | rel p t => exact f.preserve p t h

theorem natural (f : Hom A B) (ρ : Fin n → A) (a : Atom L n) :
    (a.map (A.eval ρ)).map f.toFun = a.map (B.eval (f.toFun ∘ ρ)) := by
  rw [Fact.map_map]
  exact congrArg (fun g => a.map g) (funext (f.map_term ρ))

theorem sat (f : Hom A B) {ρ : Fin n → A} {a : Atom L n} (h : Sat A ρ a) :
    Sat B (f.toFun ∘ ρ) a := by
  unfold Sat
  rw [← f.natural]
  exact f.push h
end Hom

def pi {I : Type w} (D : I → Obj.{s,r,u} L) : Obj.{s,r,max u w} L :=
  ⟨Algebra.pi (fun i => (D i).alg),fun {_} p t => ∀ i, (D i).rel p fun j => t j i⟩
def proj {I : Type w} (D : I → Obj.{s,r,u} L) (i : I) : Hom (pi D) (D i) :=
  ⟨Algebra.proj (fun i => (D i).alg) i,fun {_} _ _ h => h i⟩
def lift {I : Type w} {D : I → Obj.{s,r,v} L} (f : ∀ i, Hom A (D i)) : Hom A (pi D) :=
  ⟨Algebra.lift (fun i => (f i).toHom),fun {_} p t h i => (f i).preserve p t h⟩

theorem pi_fact {I : Type w} (D : I → Obj.{s,r,u} L) (a : Fact L (pi D)) :
    (pi D).trueAt a ↔ ∀ i, (D i).trueAt (a.map (proj D i).toFun) := by
  refine ⟨fun h i => (proj D i).push h,?_⟩
  cases a with
  | eq => exact fun h => funext h
  | rel => exact fun h => h

theorem sub_holds (f : Hom A B) (k : f.Embeds) {c} (h : Holds B c) : Holds A c := by
  intro ρ a
  apply (f.embeds_iff.mp k)
  rw [f.natural]
  exact h _ fun e t => f.sat (a e t)

theorem pi_holds {I : Type w} (D : I → Obj.{s,r,u} L) {c} (h : ∀ i, Holds (D i) c) :
    Holds (pi D) c := by
  intro ρ a
  apply (pi_fact D _).mpr
  intro i
  rw [(proj D i).natural]
  exact h i _ fun e t => (proj D i).sat (a e t)

def induced (A : Obj L) (P : A → Prop) (k : @Closed A L.Func A.ops P) : Obj L :=
  ⟨⟨Subtype P,A.alg.model.sub P k⟩,fun {_} p t => A.rel p (Subtype.val ∘ t)⟩
def inclusion (P : A → Prop) (k : @Closed A L.Func A.ops P) : Hom (induced A P k) A :=
  ⟨⟨Subtype.val,fun {_} _ _ => rfl⟩,fun {_} _ _ h => h⟩
theorem inclusion_embeds (P : A → Prop) (k : @Closed A L.Func A.ops P) :
    (inclusion P k).Embeds := ⟨fun _ _ => Subtype.ext,fun {_} _ _ h => h⟩
end Equational.Horn
