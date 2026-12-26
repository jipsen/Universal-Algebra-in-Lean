import Equational.CongruenceLattice

namespace Equational
open CompleteOrder
universe s u v

/-- Common proof for both lattices of relations on a carrier. -/
structure PairBasis (C A : Type u) [LE C] where
  rel : C → A → A → Prop
  gen : List (A × A) → C
  order : ∀ {c d}, (∀ x y, rel c x y → rel d x y) → c ≤ d
  test : ∀ {L c}, gen L ≤ c ↔ ∀ p ∈ L, rel c p.1 p.2

namespace PairBasis
variable {C A : Type u} [LE C] [CompleteOrder C] (B : PairBasis C A)

def Supports : Prop := ∀ {I : Type v} (f : I → C) {x y}, B.rel (iSup f) x y →
    ∃ L : List I, ∀ c : C, (∀ i ∈ L, f i ≤ c) → B.rel c x y

def pieces (c : C) (p : {z : A × A // B.rel c z.1 z.2}) := B.gen [p.val]
theorem sup_pieces (c : C) : iSup (B.pieces c) = c := by
  apply antisymm
  · apply iSup_le
    intro p
    apply B.test.mpr
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact p.property
  · apply B.order
    intro x y e
    let p : {z : A × A // B.rel c z.1 z.2} := ⟨(x,y),e⟩
    exact B.test.mp (le_iSup (B.pieces c) p) (x,y) (by simp [p])

theorem compact_gen (h : Supports.{u,v} B) (L) : Compact.{u,v} (B.gen L) := by
  intro I f k
  induction L with
  | nil => exact ⟨[],fun _ _ => B.test.mpr (by simp)⟩
  | cons p L ih =>
    obtain ⟨M,hm⟩ := h f (B.test.mp k p (by simp))
    obtain ⟨N,hn⟩ := ih (B.test.mpr fun q hq => B.test.mp k q (List.mem_cons_of_mem p hq))
    refine ⟨M ++ N,fun c g => B.test.mpr ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact hm c fun i hi => g i (List.mem_append.mpr (.inl hi))
    · exact B.test.mp (hn c fun i hi => g i (List.mem_append.mpr (.inr hi))) q e

theorem compact_iff (h : Supports.{u,max u v} B) (c : C) :
    Compact.{u,max u v} c ↔ ∃ L, B.gen L = c := by
  constructor
  · intro hc
    let I := {z : A × A // B.rel c z.1 z.2}
    let f : ULift.{v} I → C := fun i => B.pieces c i.down
    have k : c ≤ iSup f := by
      apply CompleteOrder.trans (b := iSup (B.pieces c))
      · rw [sup_pieces]; exact refl _
      · exact iSup_le fun i => le_iSup f (ULift.up i)
    obtain ⟨L,g⟩ := hc f k
    let M := L.map fun i => i.down.val
    refine ⟨M,antisymm (B.test.mpr ?_) (g _ ?_)⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact i.down.property
    · intro i hi
      apply B.test.mpr
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact B.test.mp (refl (B.gen M)) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · rintro ⟨L,rfl⟩
    exact B.compact_gen h L

theorem algebraic (h : Supports.{u,u} B) : Algebraic.{u,u} C :=
  fun c => ⟨_,B.pieces c,fun _ => B.compact_gen h _,B.sup_pieces c⟩
end PairBasis

variable {S : Nat → Type s} {T : Theory S} {A : Type u}

namespace Congruence
variable (a : Model T A)
def ofPairs (L : List (A × A)) := generated a (fun x y => (x,y) ∈ L)
def basis : PairBasis (Congruence a) A where
  rel c := c.r
  gen := ofPairs a
  order h _ _ e := h _ _ e
  test := by
    intro L c
    change generated a (fun x y => (x,y) ∈ L) ≤ c ↔ _
    rw [show (generated a (fun x y => (x,y) ∈ L) ≤ c) ↔ _ from generated_le_iff _ c]
    exact ⟨fun h p hp => h hp,fun h x y e => h (x,y) e⟩

theorem algebraic : Algebraic.{u,u} (Congruence a) :=
  (basis a).algebraic (fun f => finite_support f)

variable {a}
theorem compact_iff (c : Congruence a) :
    Compact.{u,max u v} c ↔ ∃ L, ofPairs a L = c :=
  (basis a).compact_iff (fun f => finite_support f) c

theorem principal_compact (x y : A) : Compact.{u,v} (principal a x y) := by
  intro I f h
  obtain ⟨L,k⟩ := finite_support f (principal_le.mp h)
  exact ⟨L,fun c g => principal_le.mpr (k c g)⟩
end Congruence

namespace InvCon
variable (a : Model T A)
def ofPairs (L : List (A × A)) := generated a (fun x y => (x,y) ∈ L)
def basis : PairBasis (InvCon a) A where
  rel c := c.r
  gen := ofPairs a
  order h _ _ e := h _ _ e
  test := by
    intro L c
    change generated a (fun x y => (x,y) ∈ L) ≤ c ↔ _
    rw [generated_le]
    exact ⟨fun h p hp => h hp,fun h x y e => h (x,y) e⟩

theorem algebraic : Algebraic.{u,u} (InvCon a) :=
  (basis a).algebraic (fun f => finite_support f)

variable {a}
theorem compact_iff (c : InvCon a) :
    Compact.{u,max u v} c ↔ ∃ L, ofPairs a L = c :=
  (basis a).compact_iff (fun f => finite_support f) c

theorem principal_compact (x y : A) : Compact.{u,v} (principal a x y) := by
  intro I f h
  obtain ⟨L,k⟩ := finite_support f (principal_le.mp h)
  exact ⟨L,fun c g => principal_le.mpr (k c g)⟩
end InvCon
end Equational
