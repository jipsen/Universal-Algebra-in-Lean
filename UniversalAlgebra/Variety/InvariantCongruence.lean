import UniversalAlgebra.Variety.Basic

/-! Fully invariant congruences: the common representation for all algebras. -/
namespace UniversalAlgebra
open CompleteOrder
universe s u
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {a : Model T A}

structure InvCon (a : Model T A) extends Congruence a where
  stable : ∀ f : Hom a a, ∀ ⦃x y⦄, r x y → r (f x) (f y)

namespace InvCon
instance : LE (InvCon a) := ⟨fun c d => ∀ ⦃x y⦄, c.r x y → d.r x y⟩
theorem ext {c d : InvCon a} (h : ∀ x y, c.r x y ↔ d.r x y) : c = d := by
  cases c with | mk c hc =>
  cases d with | mk d hd =>
  have e : c = d := Congruence.ext h
  subst d
  rfl

def intersection (P : InvCon a → Prop) : InvCon a where
  r x y := ∀ c, P c → c.r x y
  iseqv := ⟨fun x c _ => c.iseqv.refl x,fun h c k => c.iseqv.symm (h c k),
    fun h g c k => c.iseqv.trans (h c k) (g c k)⟩
  compatible f x y h c k := c.compatible f x y (fun i => h i c k)
  stable f _ _ h c k := c.stable f (h c k)

instance : CompleteOrder (InvCon a) where
  refl _ _ _ h := h
  trans h k _ _ x := k (h x)
  antisymm h k := ext fun _ _ => ⟨fun e => h e,fun e => k e⟩
  infimum := intersection
  lower h _ _ k := k _ h
  greatest h _ _ e c ht := h c ht e

def generated (a : Model T A) (R : A → A → Prop) :=
  intersection (a := a) (fun c => ∀ ⦃x y⦄, R x y → c.r x y)

theorem generated_le {R : A → A → Prop} {c : InvCon a} :
    generated a R ≤ c ↔ ∀ ⦃x y⦄, R x y → c.r x y :=
  ⟨fun h _ _ e => h (fun _ k => k e),fun h _ _ e => e c h⟩

end InvCon
end UniversalAlgebra
