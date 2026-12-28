import UniversalAlgebra

/-!
# Multiples and residues

Starting from addition on the natural numbers, construct two families of
commutative monoids without reproving any of the monoid laws.
-/

namespace Transfers
open UniversalAlgebra

equational class SumMonoid (A : Type u) where
  zero : A
  plus : A → A → A
  left (x : A) : plus zero x = x
  right (x : A) : plus x zero = x
  assoc (x y z : A) : plus (plus x y) z = plus x (plus y z)
  comm (x y : A) : plus x y = plus y x

def naturals : Model SumMonoid.Law Nat :=
  SumMonoid.toModel {
    zero := 0, plus := Nat.add
    left := Nat.zero_add, right := Nat.add_zero
    assoc := Nat.add_assoc, comm := Nat.add_comm }

/-- The multiples of `d` are closed under zero and addition. -/
abbrev multiples (d : Nat) : SumMonoid {x : Nat // d ∣ x} :=
  SumMonoid.ofModel (naturals.sub (fun x => d ∣ x) (by
    intro n f a ha
    cases f with
    | zero => exact Nat.dvd_zero d
    | plus => exact Nat.dvd_add (ha 0) (ha 1)))

example (x y : {x : Nat // 2 ∣ x}) : x.val + y.val = y.val + x.val := by
  letI := multiples 2
  exact congrArg Subtype.val (SumMonoid.comm x y)

-- Give the operations on the target, with no laws assumed.
abbrev residueOps (k : Nat) : Ops SumMonoid.Sym (Fin (k + 1)) where
  act
    | .zero, _ => 0
    | .plus, a => a 0 + a 1

def reduce (k x : Nat) : Fin (k + 1) := ⟨x % (k + 1), Nat.mod_lt x (Nat.succ_pos k)⟩

/-- Reduction modulo `k + 1` is a surjective homomorphism. -/
abbrev residues (k : Nat) : SumMonoid (Fin (k + 1)) :=
  SumMonoid.ofModel (naturals.image (residueOps k) (reduce k)
    (by
      intro n f a
      cases f with
      | zero => rfl
      | plus => exact Fin.ext (Nat.add_mod (a 0) (a 1) (k + 1)))
    (fun y => ⟨y.val, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩))

example (k : Nat) (x y z : Fin (k + 1)) : x + y + z = x + (y + z) := by
  letI := residues k
  exact SumMonoid.assoc x y z

end Transfers
