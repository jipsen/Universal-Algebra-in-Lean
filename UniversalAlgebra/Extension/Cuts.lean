import UniversalAlgebra.Extension.Nucleus
namespace UniversalAlgebra.Horn
universe u v
variable {X : Type u} {Y : Type v}

namespace Frame
variable (F : Frame X) (m : F.Assoc)
abbrev base := @orderedReduct _ (F.complex m)
abbrev Nuclear := Nucleus (F.base m)
variable {F m} (J : F.Nuclear m)
instance cutLE : LE J.Fix := ⟨fun a b => a.val.sub b.val⟩
theorem adj (a : F.Down) (b : J.Fix) : J.close a ≤ b ↔ a.sub b.val := by
  exact (Down.cap_iff _ _).symm.trans ((J.adj _ _).trans (Down.cap_iff _ _))

def inter (s : J.Fix → Prop) : F.Down where
  mem x := ∀ a, s a → a.val.mem x
  lower := fun h k a e => a.val.lower h (k a e)
instance cuts : CompleteOrder J.Fix where
  refl _ _ h := h
  trans h k x e := k x (h x e)
  antisymm h k := Subtype.ext (Down.ext fun x => ⟨h x,k x⟩)
  infimum s := J.close (inter J s)
  lower h := (adj J _ _).mpr fun _ k => k _ h
  greatest h x e := (Down.cap_iff _ _).mp (J.ext _) x (fun a k => h a k x e)

abbrev closedAlgebra : ResiduatedLattice J.Fix :=
  CompleteRL.make J.fixed fun _ _ => Down.cap_iff _ _
end Frame

namespace MacNeille
open CompleteOrder
variable (P : ResiduatedPomonoid X)
def closure : P.frame.Nuclear P.frame_assoc where
  j := Frame.Down.hull
  ext _ := (Frame.Down.cap_iff _ _).mpr (Frame.Down.extensive _)
  mono h := (Frame.Down.cap_iff _ _).mpr (Frame.Down.monotone ((Frame.Down.cap_iff _ _).mp h))
  idem := Frame.Down.idempotent
  law a b := (Frame.Down.cap_iff _ _).mpr (P.nucleus a b)
abbrev Cut := (closure P).Fix
abbrev completion := Frame.closedAlgebra (closure P)
def eta (x : X) : Cut P := ⟨P.embed x,Frame.Down.hull_principal _⟩
theorem order (x y : X) : eta P x ≤ eta P y ↔ P.le x y := P.order_iff x y
theorem unit : (completion P).unit = eta P P.unit := Subtype.ext (Frame.Down.hull_principal _)
theorem mul (x y : X) : (completion P).mul (eta P x) (eta P y) = eta P (P.mul x y) :=
  Subtype.ext ((congrArg Frame.Down.hull (P.fusion_principal x y)).trans (Frame.Down.hull_principal _))
theorem left (x y : X) : (completion P).ldiv (eta P x) (eta P y) = eta P (P.ldiv x y) :=
  Subtype.ext (P.ldiv_principal x y)
theorem right (x y : X) : (completion P).rdiv (eta P x) (eta P y) = eta P (P.rdiv x y) :=
  Subtype.ext (P.rdiv_principal x y)
theorem joinDense (a : Cut P) :
    iSup (fun x : {x // a.val.mem x} => eta P x.val) = a := by
  apply antisymm
  · exact iSup_le fun x _ k => a.val.lower k x.property
  · intro x h
    exact le_iSup (fun t : {x // a.val.mem x} => eta P t.val) ⟨x,h⟩ x (P.refl x)
theorem meetDense (a : Cut P) :
    iInf (fun z : {z // a ≤ eta P z} => eta P z.val) = a := by
  apply antisymm _ (le_iInf fun z => z.property)
  intro x h
  have e : a.val.hull = a.val := a.property
  change a.val.mem x
  rw [← e]
  exact fun z k => iInf_le (fun t : {z // a ≤ eta P z} => eta P t.val) ⟨z,k⟩ x h

theorem preservesSup {I : Type v} (f : I → X) (s : X)
    (h : ∀ z, P.le s z ↔ ∀ i, P.le (f i) z) :
    iSup (fun i => eta P (f i)) = eta P s := by
  apply antisymm (iSup_le fun i => (order P _ _).mpr ((h s).mp (P.refl _) i))
  conv => rhs; rw [← meetDense P (iSup (fun i => eta P (f i)))]
  apply le_iInf
  exact fun z => (order P _ _).mpr ((h _).mpr fun i =>
    (order P _ _).mp (CompleteOrder.trans (le_iSup (fun i => eta P (f i)) i) z.property))

theorem preservesInf {I : Type v} (f : I → X) (s : X)
    (h : ∀ z, P.le z s ↔ ∀ i, P.le z (f i)) :
    iInf (fun i => eta P (f i)) = eta P s := by
  apply antisymm _ (le_iInf fun i => (order P _ _).mpr ((h s).mp (P.refl _) i))
  exact fun x k => (h x).mpr fun i => iInf_le (fun i => eta P (f i)) i x k
end MacNeille
end UniversalAlgebra.Horn

namespace UniversalAlgebra.Horn.MacNeille
open CompleteOrder
universe u
variable {X : Type u} (P : ResiduatedPomonoid X)
theorem injective {x y : X} (e : eta P x = eta P y) : x = y :=
  P.antisymm _ _ ((order P _ _).mp (e ▸ refl _)) ((order P _ _).mp (e ▸ refl _))

theorem meetCut (a b : Cut P) : (meet a b).val = a.val.cap b.val := by
  have p := le_meet.mp (refl (meet a b))
  apply Frame.Down.ext
  intro x
  refine ⟨fun k => ⟨p.1 x k,p.2 x k⟩,fun h => ?_⟩
  have t : eta P x ≤ meet a b := le_meet.mpr
    ⟨fun _ e => a.val.lower e h.1,fun _ e => b.val.lower e h.2⟩
  exact t x (P.refl _)

theorem joinCut (a b : Cut P) : (join a b).val = (a.val.cup b.val).hull := by
  change _ = ((closure P).close (a.val.cup b.val)).val
  apply congrArg Subtype.val
  apply antisymm
  · exact join_le.mpr ⟨fun _ h => Frame.Down.extensive _ _ (Or.inl h),
      fun _ h => Frame.Down.extensive _ _ (Or.inr h)⟩
  · have e := join_le.mp (refl (join a b))
    exact (Frame.adj _ _ _).mpr fun x k => k.elim (e.1 x) (e.2 x)

def embedding (X : Type u) [S : ResiduatedLattice X] :
    @ResiduatedLattice.Hom X _ S (completion (orderedReduct X)) :=
  let M := orderedReduct X
  letI := completion M
  ResiduatedLattice.Hom.mk (eta M)
    (fun x y => Subtype.ext ((LatticeRepresentation.meet_point x y).symm.trans (meetCut M (eta M x) (eta M y)).symm))
    (fun x y => Subtype.ext ((LatticeRepresentation.join_point x y).symm.trans (joinCut M (eta M x) (eta M y)).symm))
    (fun x y => (mul M x y).symm) (fun x y => (left M x y).symm)
    (fun x y => (right M x y).symm) (unit M).symm
end UniversalAlgebra.Horn.MacNeille
