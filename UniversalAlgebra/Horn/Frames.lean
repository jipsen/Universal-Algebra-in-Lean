import UniversalAlgebra.Horn.Orders

namespace UniversalAlgebra.Horn
universe u
variable {X : Type u}

abbrev orderedReduct (X : Type u) [ResiduatedLattice X] : ResiduatedPomonoid X :=
  open ResiduatedLattice in
  { unit := unit
    mul := mul
    le := le
    assoc := mul_assoc
    left := unit_mul
    right := mul_unit
    refl := meet_idem
    trans := fun _ _ _ => trans
    antisymm := fun x y p q => Eq.trans (Eq.symm p) ((meet_comm x y).trans q)
    monoL := by
      intro x y z h
      have k := mul_mono₂ z x y
      rw [show meet x y = x from h] at k
      exact k
    monoR := by
      intro x y z h
      have k := mul_mono₁ x z y
      rw [show meet x y = x from h] at k
      exact k
    ldiv := ldiv
    rdiv := rdiv
    l₁ := fun x y z => (left_adj x y z).mp
    l₂ := fun x y z => (left_adj x y z).mpr
    r₁ := fun x y z => (right_adj x y z).mp
    r₂ := fun x y z => (right_adj x y z).mpr }

/- The universal part of an ordered ternary frame. -/
horn class Frame (X : Type u) where
  unit : X
  le : X → X → Prop
  R : X → X → X → Prop
  refl (x : X) : le x x
  trans (x y z : X) : le x y → le y z → le x z
  antisymm (x y : X) : le x y → le y x → x = y
  up₁ (x y z t : X) : R x y z → le x t → R t y z
  up₂ (x y z t : X) : R x y z → le y t → R x t z
  down (x y z t : X) : R x y z → le t z → R x y t
  left (x y : X) : R unit x y → le y x
  right (x y : X) : R x unit y → le y x
  unitL (x : X) : R unit x x
  unitR (x : X) : R x unit x

namespace Frame
variable (F : Frame X)
/-- Relational associativity involves existential witnesses. -/
def Assoc := ∀ x y z t, (∃ w, F.R x y w ∧ F.R w z t) ↔ (∃ w, F.R y z w ∧ F.R x w t)

structure Down where
  mem : X → Prop
  lower : ∀ {x y}, F.le x y → mem y → mem x

namespace Down
variable {F} (a b c : Down F)
theorem ext {a b : Down F} (h : ∀ x, a.mem x ↔ b.mem x) : a = b := by
  have k := funext fun x => propext (h x)
  cases a; cases b; cases k; rfl

def cap : Down F := ⟨fun x => a.mem x ∧ b.mem x,fun e h => ⟨a.lower e h.1,b.lower e h.2⟩⟩
def cup : Down F := ⟨fun x => a.mem x ∨ b.mem x,fun e h => h.imp (a.lower e) (b.lower e)⟩

def fusion : Down F where
  mem z := ∃ x y, a.mem x ∧ b.mem y ∧ F.R x y z
  lower := by
    rintro z t k ⟨x,y,h,g,r⟩
    exact ⟨x,y,h,g,F.down _ _ _ _ r k⟩
def leftRes : Down F where
  mem y := ∀ x z, a.mem x → F.R x y z → b.mem z
  lower := fun e h x z k r => h x z k (F.up₂ _ _ _ _ r e)
def rightRes : Down F where
  mem x := ∀ y z, b.mem y → F.R x y z → a.mem z
  lower := fun e h y z k r => h y z k (F.up₁ _ _ _ _ r e)

def sub := ∀ x, a.mem x → b.mem x
theorem cap_iff : a.cap b = a ↔ a.sub b := by
  constructor
  · intro e x h
    have t : (a.cap b).mem x := e.symm ▸ h
    exact t.2
  · exact fun k => ext fun x => ⟨And.left,fun h => ⟨h,k x h⟩⟩
theorem left_adj : (a.fusion b).sub c ↔ b.sub (a.leftRes c) := by
  refine ⟨fun h y g x z k r => h z ⟨x,y,k,g,r⟩,?_⟩
  rintro h z ⟨x,y,k,g,r⟩
  exact h y g x z k r
theorem right_adj : (a.fusion b).sub c ↔ a.sub (c.rightRes b) := by
  refine ⟨fun h x k y z g r => h z ⟨x,y,k,g,r⟩,?_⟩
  rintro h z ⟨x,y,k,g,r⟩
  exact h x k y z g r

theorem assoc (m : F.Assoc) : (a.fusion b).fusion c = a.fusion (b.fusion c) := by
  apply ext
  intro t
  constructor
  · rintro ⟨w,z,⟨x,y,p,q,r⟩,s,g⟩
    obtain ⟨v,i,j⟩ := (m x y z t).mp ⟨w,r,g⟩
    exact ⟨x,v,p,⟨y,z,q,s,i⟩,j⟩
  · rintro ⟨x,v,p,⟨y,z,q,s,i⟩,j⟩
    obtain ⟨w,r,g⟩ := (m x y z t).mpr ⟨v,i,j⟩
    exact ⟨w,z,⟨x,y,p,q,r⟩,s,g⟩
end Down

def principal (x : X) : Down F := ⟨fun y => F.le y x,fun e h => F.trans _ _ _ e h⟩
theorem one_left (a : Down F) : (F.principal F.unit).fusion a = a := by
  apply Down.ext
  intro t
  refine ⟨?_,fun h => ⟨F.unit,t,F.refl _,h,F.unitL _⟩⟩
  rintro ⟨x,y,k,h,r⟩
  exact a.lower (F.left _ _ (F.up₁ _ _ _ _ r k)) h
theorem one_right (a : Down F) : a.fusion (F.principal F.unit) = a := by
  apply Down.ext
  intro t
  refine ⟨?_,fun h => ⟨t,F.unit,h,F.refl _,F.unitR _⟩⟩
  rintro ⟨x,y,h,k,r⟩
  exact a.lower (F.right _ _ (F.up₂ _ _ _ _ r k)) h

open Down in
abbrev complex (m : F.Assoc) : ResiduatedLattice F.Down where
  meet := cap
  join := cup
  mul := fusion
  unit := F.principal F.unit
  ldiv := leftRes
  rdiv := rightRes
  meet_idem _ := ext fun _ => ⟨And.left,fun h => ⟨h,h⟩⟩
  join_idem _ := ext fun _ => ⟨fun h => h.elim id id,Or.inl⟩
  meet_comm _ _ := ext fun _ => and_comm
  join_comm _ _ := ext fun _ => or_comm
  meet_assoc _ _ _ := ext fun _ => and_assoc
  join_assoc _ _ _ := ext fun _ => or_assoc
  meet_absorb _ _ := ext fun _ => ⟨And.left,fun h => ⟨h,.inl h⟩⟩
  join_absorb _ _ := ext fun _ => ⟨fun h => h.elim id And.left,Or.inl⟩
  mul_assoc a b c := assoc a b c m
  unit_mul := F.one_left
  mul_unit := F.one_right
  mul_mono₂ _ _ _ := (cap_iff _ _).mpr (by
    rintro _ ⟨x,y,h,k,r⟩
    exact ⟨x,y,h,k.2,r⟩)
  mul_mono₁ _ _ _ := (cap_iff _ _).mpr (by
    rintro _ ⟨x,y,h,k,r⟩
    exact ⟨x,y,h.2,k,r⟩)
  ldiv_mono _ _ _ := (cap_iff _ _).mpr fun _ h x z k r => (h x z k r).2
  rdiv_mono _ _ _ := (cap_iff _ _).mpr fun _ h y z k r => (h y z k r).2
  ldiv_unit _ _ := (cap_iff _ _).mpr ((left_adj _ _ _).mp fun _ h => h)
  rdiv_unit _ _ := (cap_iff _ _).mpr ((right_adj _ _ _).mp fun _ h => h)
  ldiv_eval _ _ := (cap_iff _ _).mpr ((left_adj _ _ _).mpr fun _ h => h)
  rdiv_eval _ _ := (cap_iff _ _).mpr ((right_adj _ _ _).mpr fun _ h => h)
end Frame
end UniversalAlgebra.Horn
