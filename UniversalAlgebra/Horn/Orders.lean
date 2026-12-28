import UniversalAlgebra.Horn.Structures
import UniversalAlgebra.Structures.ResiduatedLattice

namespace UniversalAlgebra.Horn
universe u
variable {X : Type u}

structure Compatible (P : Pomonoid X) where
  r : X → X → Prop
  extendsLe : ∀ {x y}, P.le x y → r x y
  trans : ∀ {x y z}, r x y → r y z → r x z
  mul : ∀ {x y z w}, r x y → r z w → r (P.mul x z) (P.mul y w)

namespace Compatible
variable {P : Pomonoid X} (p : Compatible P)
theorem refl (x) : p.r x x := p.extendsLe (P.refl _)
def eqv : Setoid X where
  r x y := p.r x y ∧ p.r y x
  iseqv := ⟨fun x => ⟨p.refl x,p.refl x⟩,And.symm,
    fun h k => ⟨p.trans h.1 k.1,p.trans k.2 h.2⟩⟩
abbrev cls := Quotient.mk p.eqv

abbrev quotient : Pomonoid (Quotient p.eqv) where
  unit := p.cls P.unit
  mul := Quotient.lift₂ (fun x y => p.cls (P.mul x y))
    (fun _ _ _ _ h k => Quotient.sound ⟨p.mul h.1 k.1,p.mul h.2 k.2⟩)
  le := Quotient.lift₂ p.r fun _ _ _ _ h k => propext
    ⟨fun t => p.trans h.2 (p.trans t k.1),fun t => p.trans h.1 (p.trans t k.2)⟩
  assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg p.cls (P.assoc a b c)
  left x := Quotient.inductionOn x fun a => congrArg p.cls (P.left a)
  right x := Quotient.inductionOn x fun a => congrArg p.cls (P.right a)
  refl x := Quotient.inductionOn x fun a => p.refl a
  trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h k => p.trans h k
  antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h,k⟩
  monoL x y z := Quotient.inductionOn₃ x y z fun _ _ c h => p.mul (p.refl c) h
  monoR x y z := Quotient.inductionOn₃ x y z fun _ _ c h => p.mul h (p.refl c)

def projection : Hom P.toObj p.quotient.toObj where
  toFun := p.cls
  map_op := by intro n op t; cases op <;> rfl
  preserve := by intro n op t; cases op; exact p.extendsLe

abbrev OrderCon (P : Pomonoid X) := Con Pomonoid.theory.positive P.toObj
def toCon : OrderCon P := Con.kernel p.projection (Pomonoid.models p.quotient).1

variable (d : OrderCon P)
abbrev target := Pomonoid.ofObj d.quotient ⟨d.model,by intro t h; cases h⟩

def ofCon : Compatible P where
  r x y := (target d).le (d.q x) (d.q y)
  extendsLe := by
    intro x y h
    have k := d.q.preserve .le (cons x (cons y nil)) h
    have e : d.q.toFun ∘ cons x (cons y nil) = cons (d.q x) (cons (d.q y) nil) :=
      (cons_ext rfl (cons_ext rfl (nil_ext _))).symm
    rw [e] at k
    exact k
  trans := fun {_ _ _} => (target d).trans _ _ _
  mul := by
    intro x y z w h k
    have e (i j : X) : d.q (P.mul i j) = (target d).mul (d.q i) (d.q j) := by
      have a := d.q.map_op .mul (cons i (cons j nil))
      rw [show d.q.toFun ∘ cons i (cons j nil) = cons (d.q i) (cons (d.q j) nil)
        from (cons_ext rfl (cons_ext rfl (nil_ext _))).symm] at a
      exact a
    rw [e,e]
    exact (target d).trans _ _ _ ((target d).monoR _ _ _ h) ((target d).monoL _ _ _ k)


theorem order_iff (x y : X) : (ofCon d).r x y ↔ d.has (.rel .le (cons x (cons y nil))) := by
  rw [← d.exact_q]
  change _ ↔ d.quotient.rel .le (d.q.toFun ∘ cons x (cons y nil))
  rw [show d.q.toFun ∘ cons x (cons y nil) = cons (d.q x) (cons (d.q y) nil)
    from (cons_ext rfl (cons_ext rfl (nil_ext _))).symm]
  rfl

theorem recovered : ofCon p.toCon = p := by
  have h : (ofCon p.toCon).r = p.r :=
    funext fun x => funext fun y => propext (order_iff p.toCon x y)
  generalize ofCon p.toCon = q at *
  cases q; cases p; cases h; rfl

theorem equality_iff (x y : X) : d.has (.eq x y) ↔ (ofCon d).r x y ∧ (ofCon d).r y x := by
  rw [← d.exact_q]
  change d.q x = d.q y ↔ _
  constructor
  · intro e
    change (target d).le (d.q x) (d.q y) ∧ (target d).le (d.q y) (d.q x)
    rw [e]
    exact ⟨(target d).refl _,(target d).refl _⟩
  · exact fun h => (target d).antisymm _ _ h.1 h.2

theorem recovered_con : (ofCon d).toCon = d := by
  apply Con.ext
  intro a
  cases a with
  | eq x y => exact  (Iff.intro (@Quotient.exact X (ofCon d).eqv x y) Quotient.sound).trans (equality_iff d x y).symm
  | rel p t =>
    cases p
    have e : cons (t 0) (cons (t 1) nil) = t := cons_ext rfl (cons_ext rfl (nil_ext _))
    exact (order_iff d (t 0) (t 1)).trans (by rw [e])

theorem order_iso (c : OrderCon P) :
    d ≤ c ↔ ∀ x y, (ofCon d).r x y → (ofCon c).r x y := by
  constructor
  · exact fun k x y t => (order_iff c x y).mpr (k _ ((order_iff d x y).mp t))
  intro k a h
  cases a with
  | eq x y =>
    obtain ⟨l,r⟩ := (equality_iff d x y).mp h
    exact (equality_iff c x y).mpr ⟨k x y l,k y x r⟩
  | rel p t =>
    cases p
    have e : cons (t 0) (cons (t 1) nil) = t := cons_ext rfl (cons_ext rfl (nil_ext _))
    have g := order_iff d (t 0) (t 1)
    have l := order_iff c (t 0) (t 1)
    rw [e] at g l
    exact l.mp (k _ _ (g.mpr h))
end Compatible
end UniversalAlgebra.Horn
