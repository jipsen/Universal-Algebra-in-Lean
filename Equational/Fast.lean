import Equational.Compute
import Equational.Quasi

namespace Equational.Search
open Quasi Birkhoff
universe u
variable {S : Nat → Type u}
namespace Table
variable (D : Table S)

def clauseTest (c : Clause S) : Decidable (Holds D.alg c) := by
  letI := D.eq
  unfold Holds Sat
  refine @Enum.all _ (D.el.tuples c.n) _ ?_
  intro r
  exact inferInstance

/-- Export one operation in lexicographic tuple order, last argument fastest. -/
def values {n} (op : S n) : List Nat := by
  letI := D.eq
  let e := D.el.unique
  exact (e.tuples n).items.map fun x => e.items.idxOf (D.op op x)


def diagram (ops : Enum (Σ n, S n)) : Enum (Row D.alg) where
  items := ops.items.flatMap fun i => (D.el.tuples i.1).items.map fun x => ⟨i.1,i.2,x⟩
  covers := by
    rintro ⟨n,op,x⟩
    exact List.mem_flatMap.mpr ⟨⟨n,op⟩,ops.covers _,List.mem_map.mpr
      ⟨x,(D.el.tuples n).covers _,rfl⟩⟩

/-- A finite diagram needs no ultraproduct, even for an infinite class K. -/
theorem quasi_iff (ops : Enum (Σ n, S n)) (K : ClassOf S) :
    ℚ K D.alg ↔ Separates K D.alg := by
  rw [generated]
  constructor
  · intro h x y ne
    obtain ⟨B,k,r,d,g⟩ := localMap h x y ne (D.diagram ops).items
    exact ⟨B,k,⟨r,fun {n} op a => g ⟨n,op,a⟩ ((D.diagram ops).covers _)⟩,d⟩
  · exact fun h _ l => separated h l

def quasiTest (ops : Enum (Σ n, S n)) (L : List (Table S)) :
    Decidable (ℚ (family L) D.alg) := by
  letI := D.eq
  let P := fun x y : D => ∃ E ∈ L, ∃ f : Algebra.Hom D.alg E.alg, f x ≠ f y
  have eq : (∀ x y : D, x ≠ y → P x y) ↔ ℚ (family L) D.alg := by
    rw [D.quasi_iff ops]
    constructor
    · intro h x y ne
      obtain ⟨E,k,f,d⟩ := h x y ne
      exact ⟨E.alg,⟨E,k,rfl⟩,f,d⟩
    · intro h x y ne
      obtain ⟨_,⟨E,k,rfl⟩,f,d⟩ := h x y ne
      exact ⟨E,k,f,d⟩
  refine @decidable_of_iff _ _ eq ?_
  refine @Enum.all _ D.el _ fun x => @Enum.all _ D.el _ fun y => ?_
  haveI : Decidable (P x y) := by
    refine @List.decidableBEx _ _ ?_ _
    intro E
    letI := E.eq
    exact (D.homs E (symbols ops)).some _
  exact inferInstance
end Table
end Equational.Search
