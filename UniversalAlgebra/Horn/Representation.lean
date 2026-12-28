import UniversalAlgebra.Horn.Frames

namespace UniversalAlgebra.Horn
universe u
variable {X : Type u}
namespace Pomonoid
variable (P : Pomonoid X)

abbrev frame : Frame X where
  le := P.le
  unit := P.unit
  R x y z := P.le z (P.mul x y)
  refl := P.refl
  trans := P.trans
  antisymm := P.antisymm
  up₁ _ _ _ _ r h := P.trans _ _ _ r (P.monoR _ _ _ h)
  up₂ _ _ _ _ r h := P.trans _ _ _ r (P.monoL _ _ _ h)
  down _ _ _ _ r h := P.trans _ _ _ h r
  left x _ h := by rw [P.left] at h; exact h
  right x _ h := by rw [P.right] at h; exact h
  unitL x := by rw [P.left]; exact P.refl _
  unitR x := by rw [P.right]; exact P.refl _

theorem frame_assoc : P.frame.Assoc := by
  intro x y z t
  constructor
  · rintro ⟨w,r,h⟩
    refine ⟨P.mul y z,P.refl _,?_⟩
    change P.le t (P.mul x (P.mul y z))
    rw [← P.assoc]
    exact P.trans _ _ _ h (P.monoR _ _ _ r)
  · rintro ⟨w,r,h⟩
    refine ⟨P.mul x y,P.refl _,?_⟩
    change P.le t (P.mul (P.mul x y) z)
    rw [P.assoc]
    exact P.trans _ _ _ h (P.monoL _ _ _ r)

abbrev embed (x : X) := P.frame.principal x

theorem order_iff (x y : X) : (P.embed x).sub (P.embed y) ↔ P.le x y :=
  ⟨fun h => h x (P.refl x),fun h _ k => P.trans _ _ _ k h⟩

theorem fusion_principal (x y : X) :
    (P.embed x).fusion (P.embed y) = P.embed (P.mul x y) := by
  apply Frame.Down.ext
  intro z
  refine ⟨?_,fun h => ⟨x,y,P.refl _,P.refl _,h⟩⟩
  rintro ⟨a,b,i,j,k⟩
  exact P.trans _ _ _ k (P.trans _ _ _ (P.monoR _ _ b i) (P.monoL _ _ x j))
end Pomonoid

namespace ResiduatedPomonoid
variable (P : ResiduatedPomonoid X)
abbrev envelope := P.toPomonoid.frame.complex P.toPomonoid.frame_assoc

theorem ldiv_principal (x z : X) :
    (P.embed x).leftRes (P.embed z) = P.embed (P.ldiv x z) := by
  apply Frame.Down.ext
  intro y
  refine ⟨fun h => P.l₁ _ _ _ (h x (P.mul x y) (P.refl _) (P.refl _)),?_⟩
  intro h a b k r
  exact P.trans _ _ _ r (P.trans _ _ _ (P.monoR _ _ y k) (P.l₂ _ _ _ h))

theorem rdiv_principal (z y : X) :
    (P.embed z).rightRes (P.embed y) = P.embed (P.rdiv z y) := by
  apply Frame.Down.ext
  intro x
  refine ⟨fun h => P.r₁ _ _ _ (h y (P.mul x y) (P.refl _) (P.refl _)),?_⟩
  intro h a b k r
  exact P.trans _ _ _ r (P.trans _ _ _ (P.monoL _ _ x k) (P.r₂ _ _ _ h))

def principalHom : Hom P.toObj (@orderedReduct _ P.envelope).toObj where
  toFun := P.embed
  map_op := by
    intro n op t
    cases op
    · rfl
    · exact (P.fusion_principal _ _).symm
    · exact (P.ldiv_principal _ _).symm
    · exact (P.rdiv_principal _ _).symm
  preserve := by
    intro n p t h
    cases p
    exact (Frame.Down.cap_iff _ _).mpr ((P.order_iff _ _).mpr h)

theorem principal_embeds : P.principalHom.Embeds := by
  constructor
  · intro x y e
    change P.embed x = P.embed y at e
    apply P.antisymm
    · apply (P.order_iff _ _).mp; rw [e]; exact fun _ h => h
    · apply (P.order_iff _ _).mp; rw [e]; exact fun _ h => h
  · intro n p t h
    cases p
    exact (P.order_iff _ _).mp ((Frame.Down.cap_iff _ _).mp h)
end ResiduatedPomonoid

namespace Frame.Down
variable {F : Frame X}
def hull (a : F.Down) : F.Down where
  mem x := ∀ z, (∀ y, a.mem y → F.le y z) → F.le x z
  lower := fun k h z g => F.trans _ _ _ k (h z g)

theorem extensive (a : F.Down) : a.sub a.hull := fun x h _ k => k x h
theorem monotone {a b : F.Down} (h : a.sub b) : a.hull.sub b.hull :=
  fun _ k z g => k z fun x e => g x (h x e)
theorem idempotent (a : F.Down) : a.hull.hull = a.hull :=
  ext fun x => ⟨fun h z k => h z fun _ e => e z k,a.hull.extensive x⟩
theorem hull_principal (x : X) : (F.principal x).hull = F.principal x :=
  ext fun y => ⟨fun h => h x fun _ e => e,(F.principal x).extensive y⟩
end Frame.Down

namespace LatticeRepresentation
open ResiduatedLattice
variable [ResiduatedLattice X]
abbrev point (x : X) := (orderedReduct X).embed x

theorem meet_point (x y : X) : (point x).cap (point y) = point (meet x y) := by
  apply Frame.Down.ext
  intro z
  change le z x ∧ le z y ↔ le z (meet x y)
  constructor
  · rintro ⟨h,k⟩
    unfold le at *
    rw [← meet_assoc,h,k]
  · intro h
    have k (a b : X) : le (meet a b) b := by
      unfold le
      rw [meet_assoc,meet_idem]
    exact ⟨ResiduatedLattice.trans h (by rw [meet_comm x y]; exact k _ _),ResiduatedLattice.trans h (k _ _)⟩

theorem join_point (x y : X) :
    ((point x).cup (point y)).hull = point (join x y) := by
  apply Frame.Down.ext
  intro z
  have aux (a b : X) : le a b ↔ join a b = b := by
    constructor
    · intro h
      have e := join_absorb b a
      rw [meet_comm b a,show meet a b = a from h] at e
      exact (join_comm a b).trans e
    · intro h
      exact (congrArg (meet a) h.symm).trans (meet_absorb _ _)
  constructor
  · intro h
    apply h (join x y)
    rintro w (k|k)
    · exact ResiduatedLattice.trans k (meet_absorb _ _)
    · exact ResiduatedLattice.trans k (by rw [join_comm]; exact meet_absorb _ _)
  · intro h t g
    apply ResiduatedLattice.trans (show le z (join x y) from h)
    have i := (aux x t).mp (g x (.inl (meet_idem _)))
    have j := (aux y t).mp (g y (.inr (meet_idem _)))
    apply (aux _ _).mpr
    rw [join_assoc,j,i]
end LatticeRepresentation

namespace ResiduatedPomonoid
variable (P : ResiduatedPomonoid X)

/-- The MacNeille closure is a nucleus. Each of the two applications of
closure moves one variable across the inequality by residuation. -/
theorem nucleus (a b : P.frame.Down) :
    (a.hull.fusion b.hull).sub (a.fusion b).hull := by
  rintro t ⟨x,y,h,k,r⟩ z u
  apply P.trans _ _ _ r
  apply P.r₂
  apply h
  intro v hv
  apply P.r₁
  apply P.l₂
  apply k
  intro w hw
  exact P.l₁ _ _ _ (u (P.mul v w) ⟨v,w,hv,hw,P.refl _⟩)
end ResiduatedPomonoid
end UniversalAlgebra.Horn
