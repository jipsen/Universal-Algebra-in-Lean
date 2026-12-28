import UniversalAlgebra.Finite.SICatalogue
import UniversalAlgebra.Variety.Subvariety
namespace UniversalAlgebra.Search
open Birkhoff CompleteOrder
universe u v w
structure LatticeIso (α : Type u) (β : Type v) [LE α] [LE β] where
  forward : α → β
  backward : β → α
  left : ∀ a, backward (forward a) = a
  right : ∀ b, forward (backward b) = b
  order : ∀ {a b}, a ≤ b ↔ forward a ≤ forward b

namespace Catalogue
variable {S : Nat → Type u} {V : Variety S}
structure Down (C : Catalogue V) where
  has : C.Index → Prop
  lower : ∀ {i j}, C.below i j → has j → has i

variable {C : Catalogue V}
instance : LE C.Down := ⟨fun X Y => ∀ i, X.has i → Y.has i⟩
theorem Down.ext {X Y : C.Down} (e : ∀ i, X.has i ↔ Y.has i) : X = Y := by
  cases X with | mk x hx =>
  cases Y with | mk y hy =>
  have g : x = y := funext fun i => propext (e i)
  subst y; rfl

instance : CompleteOrder C.Down where
  refl _ _ e := e
  trans h k i e := k i (h i e)
  antisymm h k := Down.ext fun i => ⟨h i,k i⟩
  infimum P := {
    has i := ∀ D, P D → D.has i
    lower := fun e k D h => D.lower e (k D h) }
  lower h _ k := k _ h
  greatest h _ k D hd := h D hd _ k

variable (C)
def encode (W : Subvariety V) : C.Down where
  has i := W.obj.members (C.atIndex i)
  lower := fun h e => HS.closed h (V := W.obj) e

def picked (D : C.Down) : ClassOf S :=
  fun A => ∃ i, D.has i ∧ C.atIndex i = A

theorem picked_finite (D : C.Down) : FiniteGenerators (C.picked D) := by
  constructor
  · exact ⟨C.reps.map Table.alg,by
      rintro _ ⟨i,_,rfl⟩
      exact List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩⟩
  · rintro _ ⟨i,_,rfl⟩
    exact ⟨_,(C.reps.get i).el.covers⟩

def decode (D : C.Down) : Subvariety V where
  obj := Variety.generate (C.picked D)
  below := Variety.generate_le.mpr (by
    rintro _ ⟨i,_,rfl⟩
    exact (C.point i).1)

theorem decode_le {D : C.Down} {W : Subvariety V} :
    C.decode D ≤ W ↔ D ≤ C.encode W := by
  constructor
  · intro h i e
    exact h _ (extensive (K := C.picked D) ⟨i,e,rfl⟩)
  · intro h
    apply Variety.generate_le.mpr
    rintro _ ⟨i,e,rfl⟩
    exact h i e

theorem order_iff {W U : Subvariety V} : W ≤ U ↔ C.encode W ≤ C.encode U := by
  constructor
  · exact fun h _ e => h _ e
  · intro h
    change W.obj ≤ U.obj
    intro A ha
    have k : 𝕍 (siPart W.obj.members) A := by rw [generated_by_si]; exact ha
    refine least U.obj.stable ?_ k
    rintro B ⟨hb,si⟩
    obtain ⟨i,e⟩ := C.represents (A := B) ⟨W.below _ hb,si⟩
    exact e.hs.closed (V := U.obj) (h i (e.symm.hs.closed (V := W.obj) hb))

@[simp] theorem decode_encode (W : Subvariety V) : C.decode (C.encode W) = W :=
  antisymm (C.decode_le.mpr (refl _)) (C.order_iff.mpr (C.decode_le.mp (refl _)))

@[simp] theorem encode_decode (cd : ClassCD V.members) (D : C.Down) :
    C.encode (C.decode D) = D := by
  apply antisymm _ (C.decode_le.mp (refl _))
  intro i hi
  have subcd : ClassCD (𝕍 (C.picked D)) := fun A h => cd A ((C.decode D).below A h)
  have g := finite_jonsson (C.picked_finite D) subcd (C.atIndex i) ⟨hi,(C.point i).2⟩
  obtain ⟨_,⟨j,hj,rfl⟩,k⟩ := hs_iff.mp g
  exact D.lower k hj

def iso (cd : ClassCD V.members) : LatticeIso (Subvariety V) C.Down :=
  ⟨C.encode,C.decode,C.decode_encode,C.encode_decode cd,C.order_iff⟩

theorem mem_inf {I : Type w} (f : I → Subvariety V) (i : C.Index) :
    (C.encode (iInf f)).has i ↔ ∀ j, (C.encode (f j)).has i := by
  let D : C.Down := ⟨fun k => C.below k i,fun h g => HS.trans h g⟩
  have e (W : Subvariety V) : (C.encode W).has i ↔ C.decode D ≤ W :=
    ⟨fun g => C.decode_le.mpr fun _ h => (C.encode W).lower h g,
      fun h => C.decode_le.mp h i (HS.refl _)⟩
  exact ⟨fun h j => C.order_iff.mp (iInf_le f j) i h,
    fun h => (e _).mpr (le_iInf fun j => (e _).mp (h j))⟩

theorem mem_sup (cd : ClassCD V.members) {I : Type w} (f : I → Subvariety V) (i : C.Index) :
    (C.encode (iSup f)).has i ↔ ∃ j, (C.encode (f j)).has i := by
  let D : C.Down := {
    has k := ∃ j, (C.encode (f j)).has k
    lower := fun e ⟨j,h⟩ => ⟨j,(C.encode (f j)).lower e h⟩ }
  have k : iSup f ≤ C.decode D := by
    apply iSup_le
    intro j
    rw [C.order_iff,C.encode_decode cd]
    exact fun _ h => ⟨j,h⟩
  have h := C.order_iff.mp k
  rw [C.encode_decode cd] at h
  exact ⟨h i,fun ⟨j,g⟩ => C.order_iff.mp (le_iSup f j) i g⟩

end Catalogue

theorem subvariety_downsets {K : ClassOf S} (fin : FiniteGenerators K)
    (cd : ClassCD (𝕍 K)) :
    ∃ C : Catalogue (Variety.generate K),
      Nonempty (LatticeIso (Subvariety (Variety.generate K)) C.Down) := by
  obtain ⟨C⟩ := catalogue_exists fin cd
  exact ⟨C,⟨C.iso cd⟩⟩
end UniversalAlgebra.Search
