import UniversalAlgebra.Finite.Downsets
namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u} {V : Variety S}
namespace Table
variable (D : Table S)
/-- Choose one labelling per congruence, comparing kernels extensionally. -/
def partition (p : D.Block) : List (List Bool) := by
  letI := D.eq
  exact D.el.items.map fun x => D.el.items.map fun y => decide (p.val x = p.val y)

theorem partition_iff (p q : D.Block) : D.partition p = D.partition q ↔ D.con p = D.con q := by
  letI := D.eq
  simp only [partition,List.map_inj_left]
  constructor
  · intro h
    exact Congruence.ext fun x y => by
      have k := h x (D.el.covers x) y (D.el.covers y)
      change (p.val x = p.val y) ↔ (q.val x = q.val y)
      rw [← decide_eq_true_iff (p := p.val x = p.val y), k,decide_eq_true_iff]
  · intro h x _ y _
    have k : (p.val x = p.val y) ↔ (q.val x = q.val y) := by
      change (D.con p).r x y ↔ (D.con q).r x y
      rw [h]
    simp [k]

def partitions (c : Checks S) : List (List (List Bool)) :=
  ((D.canonical c).map D.partition).eraseDups

theorem partitions_cover (c : Checks S) (d : Congruence D.alg.model) :
    ∃ p, D.con p = d ∧ D.partition p ∈ D.partitions c := by
  obtain ⟨p,hp,h⟩ := D.canonical_cover c d
  exact ⟨p,h,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

def size : Nat := by
  letI := D.eq
  exact D.el.unique.items.length
def subalgebras (c : Checks S) := (D.domains c).items.map D.sub
def quotients (c : Checks S) := uniqueIso c ((D.canonical c).map D.quotient)
end Table

namespace Catalogue
variable (C : Catalogue V) (c : Checks S)
def matrix : List (List Bool) :=
  List.ofFn fun i : C.Index => List.ofFn fun j : C.Index =>
    (C.reps.get i).leHS (C.reps.get j) c
theorem matrix_spec (i j : C.Index) :
    ((C.matrix c)[i.val]'(by simp [matrix]))[j.val]'(by
      simp [matrix]) = true ↔ C.below i j := by
  simp only [matrix,List.getElem_ofFn]
  exact Table.leHS_iff _ _ _

def lowerBits (b : C.Index → Bool) :=
  ∀ i j : C.Index, C.below i j → b j = true → b i = true
/-- Cache the HS matrix once per enumeration. -/
@[instance_reducible] def lowerTest : DecidablePred C.lowerBits := by
  let M := C.matrix c
  letI : ∀ i j, Decidable (C.below i j) := fun i j =>
    decidable_of_iff (((M[i.val]'(by simp [M,matrix]))[j.val]'(by simp [M,matrix])) = true)
      (C.matrix_spec c i j)
  intro b
  unfold lowerBits
  exact inferInstance

def downsets : Enum C.Down := by
  letI := C.lowerTest c
  let M := ((Enum.fin C.reps.length).maps Enum.bool).select C.lowerBits
  refine M.mapOnto (fun b => ⟨fun i => b.val i = true,fun {i j} => b.property i j⟩) ?_
  intro D
  classical
  let b := fun i => decide (D.has i)
  have k : C.lowerBits b := fun _ _ e g => decide_eq_true (D.lower e (of_decide_eq_true g))
  exact ⟨⟨b,k⟩,Down.ext fun i => by change decide (D.has i) = true ↔ _; simp⟩

def varieties (_cd : ClassCD V.members) : Enum (Subvariety V) :=
  (C.downsets c).mapOnto C.decode fun W => ⟨_,C.decode_encode W⟩

def mask (D : C.Down) [DecidablePred D.has] := List.ofFn (fun i => decide (D.has i))

def masks : List (List Bool) := by
  letI := C.lowerTest c
  exact Enum.nub <| (((Enum.fin C.reps.length).maps Enum.bool).select C.lowerBits).items.map
    fun b => List.ofFn b.val

theorem mask_spec (l : List Bool) : l ∈ C.masks c ↔
    ∃ D : C.Down, l.length = C.reps.length ∧
      ∀ i : C.Index, (l[i.val]? = some true ↔ D.has i) := by
  letI := C.lowerTest c
  let M := ((Enum.fin C.reps.length).maps Enum.bool).select C.lowerBits
  unfold masks
  rw [Enum.mem_nub]
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    refine ⟨⟨fun i => b.val i = true,fun {i j} => b.property i j⟩,by simp,?_⟩
    intro i
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    exact Option.some.injEq _ _ |>.to_iff
  · rintro ⟨D,e,k⟩
    classical
    let b := fun i => decide (D.has i)
    have t : C.lowerBits b := fun _ _ h g => decide_eq_true (D.lower h (of_decide_eq_true g))
    refine List.mem_map.mpr ⟨_,M.covers ⟨b,t⟩,?_⟩
    apply List.ext_getElem
    · simp [e]
    intro i hi hj
    have g := k ⟨i,by omega⟩
    rw [List.getElem?_eq_getElem hj] at g
    simp only [List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    simpa [b] using g.symm
theorem masks_nodup : (C.masks c).Nodup := Enum.nodup_nub _

def Represents (l : List Bool) (W : Subvariety V) :=
  l.length = C.reps.length ∧ ∀ i : C.Index, l[i.val]? = some true ↔ W.obj.members (C.atIndex i)

theorem certified_masks (cd : ClassCD V.members) (l : List Bool) :
    l ∈ C.masks c ↔ ∃ W : Subvariety V, C.Represents l W ∧
      ∀ U : Subvariety V, C.Represents l U → U = W := by
  rw [C.mask_spec]
  have unique (U W : Subvariety V) (h : C.Represents l U) (k : C.Represents l W) :
      U = W := by
    have e : C.encode U = C.encode W := Down.ext fun i => (h.2 i).symm.trans (k.2 i)
    exact (C.decode_encode U).symm.trans ((congrArg C.decode e).trans (C.decode_encode W))
  constructor
  · rintro ⟨D,len,k⟩
    have e : C.Represents l (C.decode D) := by
      refine ⟨len,?_⟩
      change ∀ i : C.Index, _ ↔ (C.encode (C.decode D)).has i
      rwa [C.encode_decode cd]
    exact ⟨_,e,fun U h => unique U _ h e⟩
  · rintro ⟨W,h,_⟩
    exact ⟨C.encode W,h⟩

theorem all_represented (W : Subvariety V) : ∃ l ∈ C.masks c, C.Represents l W := by
  classical
  let l := List.ofFn fun i : C.Index => decide ((C.encode W).has i)
  have h : C.Represents l W := by
    refine ⟨by simp [l],?_⟩
    intro i
    unfold l
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    simp [encode]
    exact decide_eq_true_iff
  exact ⟨l,(C.mask_spec c l).mpr ⟨C.encode W,h⟩,h⟩

end Catalogue
end UniversalAlgebra.Search

namespace UniversalAlgebra.Search
open Birkhoff CompleteOrder
universe u
variable {S : Nat → Type u} {V : Variety S}
namespace Catalogue
variable (C : Catalogue V)

theorem mask_unique {l m : List Bool} {W : Subvariety V}
    (hl : C.Represents l W) (hm : C.Represents m W) : l = m := by
  apply List.ext_getElem (hl.1.trans hm.1.symm)
  intro i h k
  let j : C.Index := ⟨i,hl.1 ▸ h⟩
  have e := (hl.2 j).trans (hm.2 j).symm
  rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem k] at e
  exact Bool.eq_iff_iff.mpr (by simpa using e)

theorem mem_meet (U W : Subvariety V) (i : C.Index) :
    (C.encode (U ⊓ W)).has i ↔ (C.encode U).has i ∧ (C.encode W).has i := by
  let D : C.Down := ⟨fun j => C.below j i,fun h g => HS.trans h g⟩
  have e (Y : Subvariety V) : (C.encode Y).has i ↔ C.decode D ≤ Y :=
    ⟨fun g => C.decode_le.mpr fun _ h => (C.encode Y).lower h g,
      fun h => C.decode_le.mp h i (HS.refl _)⟩
  rw [e,e U,e W,le_meet]

theorem mem_join (cd : ClassCD V.members) (U W : Subvariety V) (i : C.Index) :
    (C.encode (U ⊔ W)).has i ↔ (C.encode U).has i ∨ (C.encode W).has i := by
  let D : C.Down := {
    has k := (C.encode U).has k ∨ (C.encode W).has k
    lower := fun h e => e.imp ((C.encode U).lower h) ((C.encode W).lower h) }
  have k : U ⊔ W ≤ C.decode D := by
    rw [join_le,C.order_iff,C.order_iff,C.encode_decode cd]
    exact ⟨fun _ h => .inl h,fun _ h => .inr h⟩
  have h := C.order_iff.mp k
  rw [C.encode_decode cd] at h
  obtain ⟨a,b⟩ := join_le.mp (refl (U ⊔ W))
  exact ⟨h i,fun e => e.elim (C.order_iff.mp a i) (C.order_iff.mp b i)⟩

include C in
theorem distributive (cd : ClassCD V.members) (U W Z : Subvariety V) :
    U ⊓ (W ⊔ Z) = (U ⊓ W) ⊔ (U ⊓ Z) := by
  have e : C.encode (U ⊓ (W ⊔ Z)) = C.encode ((U ⊓ W) ⊔ (U ⊓ Z)) := by
    apply Down.ext
    intro i
    rw [C.mem_meet,C.mem_join cd,C.mem_join cd,C.mem_meet,C.mem_meet]
    exact and_or_left
  exact (C.decode_encode _).symm.trans ((congrArg C.decode e).trans (C.decode_encode _))
end Catalogue

theorem finite_distributive {K : ClassOf S} (fin : FiniteGenerators K) (cd : ClassCD (𝕍 K)) :
    Nonempty (Enum (Subvariety (Variety.generate K))) ∧
      ∀ U W Z : Subvariety (Variety.generate K), U ⊓ (W ⊔ Z) = (U ⊓ W) ⊔ (U ⊓ Z) := by
  obtain ⟨C⟩ := catalogue_exists fin cd
  exact ⟨⟨C.varieties (oracle S) cd⟩,C.distributive cd⟩
end UniversalAlgebra.Search
