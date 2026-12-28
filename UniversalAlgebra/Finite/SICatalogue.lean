import UniversalAlgebra.Finite.Subquotients

namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u} {K : ClassOf S}

def family (L : List (Table S)) : ClassOf S := fun A => ∃ D ∈ L, D.alg = A

theorem family_finite (L : List (Table S)) : FiniteGenerators (family L) := by
  constructor
  · exact ⟨L.map Table.alg,fun _ h => List.mem_map.mpr h⟩
  · rintro _ ⟨D,_,rfl⟩
    exact ⟨D.el.items,D.el.covers⟩

theorem family_rep (fin : FiniteGenerators K) : ∃ L, family L = K := by
  classical
  obtain ⟨L,h⟩ := fin.1
  let M := (L.filter fun A => decide (K A)).attachWith K
    (fun _ k => of_decide_eq_true (List.mem_filter.mp k).2)
  have ex (i : Subtype K) : Nonempty (Enum i.val.carrier) := by
    obtain ⟨l,k⟩ := fin.2 i.val i.property
    exact ⟨⟨l,k⟩⟩
  let pack := fun i : Subtype K =>
    (⟨i.val,Classical.choice (ex i),Classical.typeDecidableEq _⟩ : Table S)
  refine ⟨M.map pack,?_⟩
  funext A
  apply propext
  constructor
  · rintro ⟨D,k,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact i.property
  · intro e
    have g : (⟨A,e⟩ : Subtype K) ∈ M := (List.mem_attachWith _ _).mpr
      (List.mem_filter.mpr ⟨h _ e,decide_eq_true e⟩)
    exact ⟨_,List.mem_map.mpr ⟨_,g,rfl⟩,rfl⟩

def uniqueIso (c : Checks S) : List (Table S) → List (Table S)
  | [] => []
  | D::L =>
    let M := uniqueIso c L
    if M.any (fun E => @decide _ (D.sameTest E c)) then M else D::M

variable (c : Checks S)
theorem hits (D : Table S) (L : List (Table S)) :
    L.any (fun E => @decide _ (D.sameTest E c)) = true ↔
    ∃ E ∈ L, Same D.alg E.alg := by
  letI : DecidablePred (fun E : Table S => Same D.alg E.alg) := fun E => D.sameTest E c
  simp [List.any_eq_true]

theorem unique_sound (L : List (Table S)) : uniqueIso c L ⊆ L := by
  induction L with
  | nil => exact fun _ e => e
  | cons D L ih =>
    simp only [uniqueIso]
    split
    · exact fun _ e => List.mem_cons_of_mem _ (ih e)
    · exact List.cons_subset_cons _ ih

theorem unique_complete {D : Table S} {L} (h : D ∈ L) :
    ∃ E ∈ uniqueIso c L, Same D.alg E.alg := by
  induction L with
  | nil => cases h
  | cons B L ih =>
    simp only [uniqueIso]
    rcases List.mem_cons.mp h with rfl|k
    · split
      · exact (hits _ _ _).mp (by assumption)
      · exact ⟨_,List.mem_cons_self,Same.refl _⟩
    · obtain ⟨E,m,e⟩ := ih k
      split
      · exact ⟨E,m,e⟩
      · exact ⟨E,List.mem_cons_of_mem _ m,e⟩

theorem unique_distinct (L : List (Table S)) :
    (uniqueIso c L).Pairwise (fun D E => ¬ Same D.alg E.alg) := by
  induction L with
  | nil => exact .nil
  | cons B L ih =>
    simp only [uniqueIso]
    split
    · exact ih
    · rename_i k
      exact List.pairwise_cons.mpr ⟨fun E h g => k ((hits _ _ _).mpr ⟨E,h,g⟩),ih⟩

def candidates (L : List (Table S)) :=
  (L.flatMap fun D => D.sections c).filter fun E => E.isSI c
def catalogue (L : List (Table S)) := uniqueIso c (candidates c L)

structure Catalogue (V : Variety S) where
  reps : List (Table S)
  valid : ∀ D ∈ reps, siPart V.members D.alg
  complete : ∀ A, siPart V.members A → ∃ D ∈ reps, Same A D.alg
  distinct : reps.Pairwise (fun D E => ¬ Same D.alg E.alg)

/-- Jónsson's lemma is used only for completeness. -/
def certified (L : List (Table S)) (cd : ClassCD (𝕍 (family L))) :
    Catalogue (Variety.generate (family L)) where
  reps := catalogue c L
  distinct := unique_distinct c _
  valid D h := by
    obtain ⟨m,t⟩ := List.mem_filter.mp (unique_sound c (candidates c L) h)
    obtain ⟨E,g,k⟩ := List.mem_flatMap.mp m
    exact ⟨(E.sound k).closed (V := Variety.generate (family L))
      (extensive (K := family L) ⟨E,g,rfl⟩),(D.isSI_iff c).mp t⟩
  complete A h := by
    obtain ⟨_,⟨D,g,rfl⟩,l⟩ := hs_iff.mp (finite_jonsson (family_finite L) cd A h)
    obtain ⟨E,k,⟨e⟩⟩ := D.complete c l
    have m : E ∈ candidates c L := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨D,g,k⟩,(E.isSI_iff c).mpr (SI.of_iso e.symm h.2)⟩
    obtain ⟨F,z,v⟩ := unique_complete c m
    exact ⟨F,z,Same.trans (B := E.alg) ⟨e⟩ v⟩

theorem catalogue_exists (fin : FiniteGenerators K) (cd : ClassCD (𝕍 K)) :
    Nonempty (Catalogue (Variety.generate K)) := by
  obtain ⟨L,rfl⟩ := family_rep fin
  exact ⟨certified (oracle S) L cd⟩

namespace Catalogue
variable {V : Variety S} (C : Catalogue V)
abbrev Index := Fin C.reps.length
def atIndex (i : C.Index) := (C.reps.get i).alg
def below (i j : C.Index) := HS (C.atIndex i) (C.atIndex j)
theorem point (i : C.Index) : siPart V.members (C.atIndex i) :=
  C.valid _ (List.get_mem _ _)
theorem represents {A} (h : siPart V.members A) : ∃ i, Same A (C.atIndex i) := by
  obtain ⟨D,k,e⟩ := C.complete A h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp k
  exact ⟨i,e⟩
theorem unique {i j : C.Index} (e : Same (C.atIndex i) (C.atIndex j)) : i = j := by
  have h := List.pairwise_iff_getElem.mp C.distinct
  apply Fin.ext
  apply Classical.byContradiction
  intro ne
  rcases Nat.lt_or_gt_of_ne ne with g|g
  · exact h _ _ i.isLt j.isLt g e
  · exact h _ _ j.isLt i.isLt g e.symm
theorem antisym {i j} (h : C.below i j) (k : C.below j i) : i = j :=
  C.unique (HS.antisymm h k ⟨(C.reps.get j).el⟩)
end Catalogue
end UniversalAlgebra.Search
