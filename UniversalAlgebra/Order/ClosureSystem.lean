import UniversalAlgebra.Order.CompleteOrder

/-! Closure systems on predicates. The order and all lattice operations are
independent of the objects represented by the predicates. -/
namespace UniversalAlgebra
universe u
variable {X : Type u}

structure PredicateClosure (X : Type u) where
  cl : (X → Prop) → X → Prop
  extensive : ∀ {a x}, a x → cl a x
  monotone : ∀ {a b}, (∀ x, a x → b x) → ∀ {x}, cl a x → cl b x
  idempotent : ∀ a, cl (cl a) = cl a

namespace PredicateClosure
variable (C : PredicateClosure X)
/-- Nested closure operators absorb one another in either order. -/
theorem absorb (D : PredicateClosure X) (h : ∀ a x, C.cl a x → D.cl a x) (a : X → Prop) :
    C.cl (D.cl a) = D.cl a ∧ D.cl (C.cl a) = D.cl a := by
  constructor
  · funext x
    exact propext ⟨fun p => (congrFun (D.idempotent a) x).mp (h _ x p), C.extensive⟩
  · funext x
    exact propext ⟨fun p => (congrFun (D.idempotent a) x).mp (D.monotone (h a) p),
      D.monotone (fun _ => C.extensive)⟩

structure Closed where
  mem : X → Prop
  stable : ∀ x, C.cl mem x → mem x

def generate (a : X → Prop) : C.Closed :=
  ⟨C.cl a,fun _ h => C.idempotent a ▸ h⟩

theorem intersection_closed (p : (X → Prop) → Prop)
    (h : ∀ a, p a → ∀ x, C.cl a x → a x) :
    ∀ x, C.cl (fun y => ∀ a, p a → a y) x → ∀ a, p a → a x :=
  fun x e a ha => h a ha x (C.monotone (fun _ k => k a ha) e)

variable {C}
instance : LE C.Closed := ⟨fun a b => ∀ x, a.mem x → b.mem x⟩
instance : CompleteOrder C.Closed where
  refl _ _ h := h
  trans h g x k := g x (h x k)
  antisymm := by
    rintro ⟨a,h⟩ ⟨b,g⟩ i j
    have e : a = b := funext fun x => propext ⟨i x,j x⟩
    cases e; rfl
  infimum p := ⟨fun x => ∀ a, p a → a.mem x,
    fun x h a k => a.stable x (C.monotone (fun _ e => e a k) h)⟩
  lower h _ k := k _ h
  greatest h _ k a e := h a e _ k

theorem generate_le (a : X → Prop) (c : C.Closed) :
    C.generate a ≤ c ↔ ∀ x, a x → c.mem x :=
  ⟨fun h x k => h x (C.extensive k),fun h x k => c.stable x (C.monotone h k)⟩

/-- An intersection-closed family yields a predicate closure operator. -/
def ofIntersections (P : (X → Prop) → Prop)
    (_h : ∀ (Q : (X → Prop) → Prop), (∀ a, Q a → P a) →
      P (fun x => ∀ a, Q a → a x)) : PredicateClosure X where
  cl a x := ∀ b, P b → (∀ y, a y → b y) → b x
  extensive ha _ _ k := k _ ha
  monotone {a b} k {x} e d hb z := e d hb (fun y hy => z y (k y hy))
  idempotent a := by
    funext x
    apply propext
    constructor
    · intro e b hb k
      exact e b hb (fun y z => z b hb k)
    · intro e b hb k
      exact k x e

theorem ofIntersections_closed (P : (X → Prop) → Prop)
    (h : ∀ (Q : (X → Prop) → Prop), (∀ a, Q a → P a) → P (fun x => ∀ a, Q a → a x))
    (a : X → Prop) :
    P a ↔ (ofIntersections P h).cl a = a := by
  constructor
  · intro ha
    funext x
    exact propext ⟨fun e => e a ha (fun _ t => t), (ofIntersections P h).extensive⟩
  · intro e
    rw [← e]
    exact h (fun b => P b ∧ ∀ y, a y → b y) (fun _ k => k.1) |> fun z => by
      have eq : (fun x => ∀ b, P b ∧ (∀ y, a y → b y) → b x) =
          (ofIntersections P h).cl a := by
        funext x
        exact propext ⟨fun k b hb hi => k b ⟨hb,hi⟩,fun k b hb => k b hb.1 hb.2⟩
      rwa [eq] at z

end PredicateClosure
end UniversalAlgebra
