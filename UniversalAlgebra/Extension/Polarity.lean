import UniversalAlgebra.Extension.Cuts
import UniversalAlgebra.Order.Polarity
namespace UniversalAlgebra.Horn
universe u v
variable {X : Type u} {Y : Type v}
/-- The two residual translations of columns are columns. -/
structure ResFrame (F : Frame X) (Y : Type v) extends Polarity X Y where
  assoc : F.Assoc
  lowerInc : ∀ {x z y}, F.le z x → inc x y → inc z y
  left : X → Y → Y
  right : Y → X → Y
  l : ∀ a b y, inc b (left a y) ↔ ∀ t, F.R a b t → inc t y
  r : ∀ a b y, inc a (right y b) ↔ ∀ t, F.R a b t → inc t y

namespace ResFrame
variable {F : Frame X} (D : ResFrame F Y)
def hull (a : F.Down) : F.Down :=
  ⟨D.cl a.mem,fun h k y e => D.lowerInc h (k y e)⟩
theorem nuclear (a b : F.Down) :
    ((D.hull a).fusion (D.hull b)).sub (D.hull (a.fusion b)) := by
  rintro t ⟨x,y,h,k,r⟩ z g
  apply (D.r x y z).mp _ t r
  apply h
  intro i hi
  apply (D.r i y z).mpr
  apply (D.l i y z).mp
  apply k
  intro j hj
  exact (D.l i j z).mpr fun w p => g w ⟨i,j,hi,hj,p⟩

def nucleus : F.Nuclear D.assoc where
  j := D.hull
  ext _ := (Frame.Down.cap_iff _ _).mpr fun _ h => D.ext h
  mono h := (Frame.Down.cap_iff _ _).mpr fun _ k => D.mono ((Frame.Down.cap_iff _ _).mp h) k
  idem a := Frame.Down.ext fun x => Iff.of_eq (congrFun (D.idem a.mem) x)
  law a b := (Frame.Down.cap_iff _ _).mpr (D.nuclear a b)
abbrev algebra := Frame.closedAlgebra D.nucleus
def toConcept (a : D.nucleus.Fix) : D.toPolarity.Concept :=
  ⟨a.val.mem,fun x h => (show D.hull a.val = a.val from a.property) ▸
    (show (D.hull a.val).mem x from h)⟩
def ofConcept (a : D.toPolarity.Concept) : D.nucleus.Fix :=
  ⟨⟨a.mem,fun h k => a.stable _ fun _ e => D.lowerInc h (e _ k)⟩,
    Frame.Down.ext fun x => ⟨a.stable x,D.ext⟩⟩
theorem roundtrip (a : D.toPolarity.Concept) : D.toConcept (D.ofConcept a) = a := rfl
theorem reverse (a : D.nucleus.Fix) : D.ofConcept (D.toConcept a) = a := rfl
end ResFrame
end UniversalAlgebra.Horn

namespace UniversalAlgebra.Horn.ResFrame
universe u
variable {X : Type u} (P : ResiduatedPomonoid X)
def orderFrame : ResFrame P.frame X where
  inc := P.le
  assoc := P.frame_assoc
  lowerInc := fun h k => P.trans _ _ _ h k
  left := P.ldiv
  right := P.rdiv
  l _ _ _ := ⟨fun h _ k => P.trans _ _ _ k (P.l₂ _ _ _ h),
    fun h => P.l₁ _ _ _ (h _ (P.refl _))⟩
  r _ _ _ := ⟨fun h _ k => P.trans _ _ _ k (P.r₂ _ _ _ h),
    fun h => P.r₁ _ _ _ (h _ (P.refl _))⟩
theorem orderClosure : (orderFrame P).nucleus = MacNeille.closure P := rfl
end UniversalAlgebra.Horn.ResFrame
