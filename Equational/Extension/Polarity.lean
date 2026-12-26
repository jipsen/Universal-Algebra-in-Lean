import Equational.Extension.Cuts
namespace Equational.Horn
universe u v
variable {X : Type u} {Y : Type v}
structure Polarity (X : Type u) (Y : Type v) where
  inc : X → Y → Prop
namespace Polarity
variable (R : Polarity X Y)
def upper (a : X → Prop) (y : Y) := ∀ x, a x → R.inc x y
def lower (b : Y → Prop) (x : X) := ∀ y, b y → R.inc x y
def cl (a : X → Prop) := R.lower (R.upper a)
theorem galois (a : X → Prop) (b : Y → Prop) :
    (∀ y, b y → R.upper a y) ↔ ∀ x, a x → R.lower b x :=
  ⟨fun h x p y q => h y q x p,fun h y q x p => h x p y q⟩
theorem ext {a : X → Prop} {x} (h : a x) : R.cl a x := fun _ k => k x h
theorem mono {a b : X → Prop} (h : ∀ x, a x → b x) {x} (k : R.cl a x) :
    R.cl b x := fun y g => k y fun z e => g z (h z e)
theorem idem (a : X → Prop) : R.cl (R.cl a) = R.cl a :=
  funext fun _ => propext ⟨fun h y k => h y fun _ e => e y k,R.ext⟩
structure Concept where
  mem : X → Prop
  stable : ∀ x, R.cl mem x → mem x
def span (a : X → Prop) : R.Concept := ⟨R.cl a,fun _ h => R.idem a ▸ h⟩
def column (y : Y) : R.Concept := ⟨fun x => R.inc x y,fun _ h => h y fun _ e => e⟩
def row (x : X) := R.span (· = x)
variable {R}
instance : LE R.Concept := ⟨fun a b => ∀ x, a.mem x → b.mem x⟩
instance : CompleteOrder R.Concept where
  refl _ _ h := h
  trans h g x k := g x (h x k)
  antisymm := by
    rintro ⟨a,h⟩ ⟨b,g⟩ i j
    have e : a = b := funext fun x => propext ⟨i x,j x⟩
    cases e; rfl
  infimum p := ⟨fun x => ∀ a, p a → a.mem x,
    fun x h a k => a.stable x (R.mono (fun _ e => e a k) h)⟩
  lower h _ k := k _ h
  greatest h _ k a e := h a e _ k
open CompleteOrder
theorem span_le (a : X → Prop) (c : R.Concept) :
    R.span a ≤ c ↔ ∀ x, a x → c.mem x :=
  ⟨fun h _ k => h _ (R.ext k),fun h _ k => c.stable _ (R.mono h k)⟩
theorem row_le (x : X) (c : R.Concept) : R.row x ≤ c ↔ c.mem x := by
  rw [row,span_le]; simp
theorem incidence (x : X) (y : Y) : R.row x ≤ R.column y ↔ R.inc x y := row_le _ _
theorem joinDense (a : R.Concept) :
    iSup (fun x : {x // a.mem x} => R.row x.val) = a :=
  antisymm (iSup_le fun x => (row_le _ _).mpr x.property)
    fun x h => (row_le x _).mp (le_iSup (fun t : {t // a.mem t} => R.row t.val) ⟨x,h⟩)
theorem meetDense (a : R.Concept) :
    iInf (fun y : {y // R.upper a.mem y} => R.column y.val) = a :=
  antisymm (fun x h => a.stable x fun y k =>
    iInf_le (fun t : {t // R.upper a.mem t} => R.column t.val) ⟨y,k⟩ x h)
    (le_iInf fun y => y.property)
end Polarity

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
end Equational.Horn

namespace Equational.Horn.ResFrame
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
end Equational.Horn.ResFrame
