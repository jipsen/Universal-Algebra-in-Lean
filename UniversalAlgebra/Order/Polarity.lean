import UniversalAlgebra.Order.ClosureSystem
namespace UniversalAlgebra.Horn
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
def closure : PredicateClosure X :=
  ⟨R.cl,R.ext,R.mono,R.idem⟩

abbrev Concept := R.closure.Closed

abbrev span (a : X → Prop) : R.Concept := R.closure.generate a
def column (y : Y) : R.Concept := ⟨fun x => R.inc x y,fun _ h => h y fun _ e => e⟩
def row (x : X) := R.span (· = x)
variable {R}
open CompleteOrder
theorem span_le (a : X → Prop) (c : R.Concept) :
    R.span a ≤ c ↔ ∀ x, a x → c.mem x := PredicateClosure.generate_le a c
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

end UniversalAlgebra.Horn
