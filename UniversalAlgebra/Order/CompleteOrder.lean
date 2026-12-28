/-! Complete order infrastructure independent of algebraic theories. -/
namespace UniversalAlgebra
universe u v
/-- Arbitrary greatest lower bounds suffice to construct every supremum. -/
class CompleteOrder (α : Type u) [LE α] where
  refl : ∀ a : α, a ≤ a
  trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  infimum : (α → Prop) → α
  lower : ∀ {p a}, p a → infimum p ≤ a
  greatest : ∀ {p a}, (∀ b, p b → a ≤ b) → a ≤ infimum p

namespace CompleteOrder
variable {α : Type u} [LE α] [CompleteOrder α] {ι : Type v}
def iInf (f : ι → α) := infimum (fun a => ∃ i, f i = a)
def iSup (f : ι → α) := infimum (fun a => ∀ i, f i ≤ a)
theorem iInf_le (f : ι → α) (i : ι) : iInf f ≤ f i := lower ⟨i,rfl⟩
theorem le_iInf {f : ι → α} {a : α} (h : ∀ i, a ≤ f i) : a ≤ iInf f := by
  apply greatest
  rintro _ ⟨i,rfl⟩
  exact h i
theorem le_iSup (f : ι → α) (i : ι) : f i ≤ iSup f :=
  greatest fun _ h => h i
theorem iSup_le {f : ι → α} {a : α} (h : ∀ i, f i ≤ a) : iSup f ≤ a :=
  lower h
def meet (a b : α) := infimum (fun x => x = a ∨ x = b)
def join (a b : α) := infimum (fun x => a ≤ x ∧ b ≤ x)
def top : α := infimum (fun _ => False)
def bot : α := infimum (fun _ => True)
theorem le_top (a : α) : a ≤ top := greatest fun _ h => False.elim h
theorem bot_le (a : α) : bot ≤ a := lower trivial
theorem le_meet {a b c : α} : c ≤ meet a b ↔ c ≤ a ∧ c ≤ b := by
  constructor
  · exact fun h => ⟨trans h (lower (.inl rfl)),trans h (lower (.inr rfl))⟩
  · intro h
    apply greatest
    rintro x (rfl|rfl)
    · exact h.1
    · exact h.2
theorem join_le {a b c : α} : join a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  ⟨fun h => ⟨trans (greatest fun _ k => k.1) h, trans (greatest fun _ k => k.2) h⟩,
   fun h => lower h⟩
end CompleteOrder
end UniversalAlgebra

namespace UniversalAlgebra.CompleteOrder
scoped infixl:70 " ⊓ " => meet
scoped infixl:65 " ⊔ " => join
scoped notation "⊤" => top
scoped notation "⊥" => bot
end UniversalAlgebra.CompleteOrder
