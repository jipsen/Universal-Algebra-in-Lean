import UniversalAlgebra.Subdirect.Basic
/-! Exhaustive finite searches. Lists need only cover their type, so
exhaustiveness proofs never rely on an ordering or on uniqueness. -/
namespace UniversalAlgebra.Search
universe u v
structure Enum (A : Type u) where
  items : List A
  covers : ∀ x, x ∈ items
namespace Enum
variable {A : Type u} {B : Type v}

def all (e : Enum A) (p : A → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ e.items, p x)
    ⟨fun h x => h x (e.covers x),fun h x _ => h x⟩

def some (e : Enum A) (p : A → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (∃ x ∈ e.items, p x)
    ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,e.covers x,h⟩⟩

def select (e : Enum A) (p : A → Prop) [DecidablePred p] : Enum (Subtype p) where
  items := (e.items.filter fun x => decide (p x)).attachWith p
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  covers x := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨e.covers _,decide_eq_true x.property⟩)

def mapOnto (e : Enum A) (f : A → B) (h : ∀ y, ∃ x, f x = y) : Enum B :=
  ⟨e.items.map f,fun y => by
    obtain ⟨x,rfl⟩ := h y
    exact List.mem_map.mpr ⟨x,e.covers _,rfl⟩⟩

def fin (n : Nat) : Enum (Fin n) := ⟨List.finRange n,List.mem_finRange⟩
def bool : Enum Bool := ⟨[false,true],by intro x; cases x <;> simp⟩

private def partialMaps [DecidableEq A] (b : Enum B) :
    (L : List A) → List ((x : A) → x ∈ L → B)
  | [] => [fun _ h => nomatch h]
  | a :: L => b.items.flatMap fun y => (partialMaps b L).map fun f x h =>
      if e : x = a then y else f x ((List.mem_cons.mp h).resolve_left e)

private theorem partial_complete [DecidableEq A] (b : Enum B) (f : A → B) (L : List A) :
    (fun x _ => f x) ∈ partialMaps b L := by
  induction L with
  | nil =>
    rw [partialMaps,List.mem_singleton]
    funext x h
    cases h
  | cons a L ih =>
    rw [partialMaps]
    refine List.mem_flatMap.mpr ⟨f a,b.covers _,List.mem_map.mpr ⟨_,ih,?_⟩⟩
    funext x h
    by_cases k : x = a
    · subst x; simp
    · simp [k]

def maps [DecidableEq A] (a : Enum A) (b : Enum B) : Enum (A → B) where
  items := (partialMaps b a.items).map fun f x => f x (a.covers x)
  covers f := List.mem_map.mpr ⟨_,partial_complete b f _,rfl⟩

def tuples (a : Enum A) (n : Nat) := (fin n).maps a

theorem inj_onto (e : Enum A) (f : A → A) (h : ∀ ⦃x y⦄, f x = f y → x = y) :
    ∀ y, ∃ x, f x = y := by
  classical
  intro y
  apply Classical.byContradiction
  intro bad
  let iter : Nat → A := Nat.rec y (fun _ => f)
  have inj : ∀ i j, iter i = iter j → i = j := by
    intro i
    induction i with
    | zero =>
      intro j g
      cases j with
      | zero => rfl
      | succ j => exact False.elim (bad ⟨iter j,g.symm⟩)
    | succ i ih =>
      intro j g
      cases j with
      | zero => exact False.elim (bad ⟨iter i,g⟩)
      | succ j => exact congrArg Nat.succ (ih j (h g))
  have nd (n : Nat) : (List.ofFn (fun i : Fin n => iter i.val)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt g
    simp only [List.getElem_ofFn] at g
    exact (Nat.ne_of_lt lt) (inj i j g)
  have k := (nd (e.items.length+1)).length_le_of_subset
    (show (List.ofFn (fun i : Fin (e.items.length+1) => iter i.val)) ⊆ e.items
      from fun {_} _ => e.covers _)
  simp at k
  omega
end Enum

abbrev Slot (F : Nat → Type u) (X : Type v) := Σ n, F n × (Fin n → X)
def slots {F : Nat → Type u} {X : Type v} (s : Enum (Σ n, F n)) (e : Enum X) :
    Enum (Slot F X) where
  items := s.items.flatMap fun i => (e.tuples i.1).items.map fun t => ⟨i.1,i.2,t⟩
  covers := by
    rintro ⟨n,p,t⟩
    exact List.mem_flatMap.mpr ⟨⟨n,p⟩,s.covers _,List.mem_map.mpr ⟨t,(e.tuples n).covers _,rfl⟩⟩

end UniversalAlgebra.Search
