import UniversalAlgebra.Congruence.CongruenceLattice
import UniversalAlgebra.Order.FactBasis

namespace UniversalAlgebra
open CompleteOrder
universe s u v


variable {S : Nat → Type s} {T : Theory S} {A : Type u}

namespace Congruence
variable (a : Model T A)
def ofPairs (L : List (A × A)) := generated a (fun x y => (x,y) ∈ L)
def basis : PairBasis (Congruence a) A where
  has c p := c.r p.1 p.2
  gen := ofPairs a
  order h x y e := h (x,y) e
  test := by
    intro L c
    change generated a (fun x y => (x,y) ∈ L) ≤ c ↔ _
    rw [show (generated a (fun x y => (x,y) ∈ L) ≤ c) ↔ _ from generated_le_iff _ c]
    exact ⟨fun h p hp => h hp,fun h x y e => h (x,y) e⟩

theorem algebraic : Algebraic.{u,u} (Congruence a) :=
  (basis a).algebraic (fun {_I} f {p} h => finite_support f (x := p.1) (y := p.2) h)

variable {a}
theorem compact_iff (c : Congruence a) :
    Compact.{u,max u v} c ↔ ∃ L, ofPairs a L = c :=
  (basis a).compact_iff (fun {_I} f {p} h => finite_support f (x := p.1) (y := p.2) h) c

theorem principal_compact (x y : A) : Compact.{u,v} (principal a x y) := by
  intro I f h
  obtain ⟨L,k⟩ := finite_support f (principal_le.mp h)
  exact ⟨L,fun c g => principal_le.mpr (k c g)⟩
end Congruence

namespace InvCon
variable (a : Model T A)
def ofPairs (L : List (A × A)) := generated a (fun x y => (x,y) ∈ L)
def basis : PairBasis (InvCon a) A where
  has c p := c.r p.1 p.2
  gen := ofPairs a
  order h x y e := h (x,y) e
  test := by
    intro L c
    change generated a (fun x y => (x,y) ∈ L) ≤ c ↔ _
    rw [generated_le]
    exact ⟨fun h p hp => h hp,fun h x y e => h (x,y) e⟩

theorem algebraic : Algebraic.{u,u} (InvCon a) :=
  (basis a).algebraic (fun {_I} f {p} h => finite_support f (x := p.1) (y := p.2) h)

variable {a}
theorem compact_iff (c : InvCon a) :
    Compact.{u,max u v} c ↔ ∃ L, ofPairs a L = c :=
  (basis a).compact_iff (fun {_I} f {p} h => finite_support f (x := p.1) (y := p.2) h) c

theorem principal_compact (x y : A) : Compact.{u,v} (principal a x y) := by
  intro I f h
  obtain ⟨L,k⟩ := finite_support f (principal_le.mp h)
  exact ⟨L,fun c g => principal_le.mpr (k c g)⟩
end InvCon
end UniversalAlgebra
