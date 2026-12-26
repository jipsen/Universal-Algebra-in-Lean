import Equational.InvariantQuotient

/-! Subvarieties of an arbitrary V correspond contravariantly to fully
invariant congruences on the actual relatively free algebra Free V.theory.laws Nat. -/
namespace Equational
open CompleteOrder
universe u v
variable {S : Nat → Type u} {V : Variety S}

structure Subvariety (V : Variety S) where
  obj : Variety S
  below : obj ≤ V

abbrev Variety.freeModel (V : Variety S) := Free.model V.theory.laws Nat
abbrev Variety.relativeCon (V : Variety S) := InvCon V.freeModel

namespace Subvariety
instance : LE (Subvariety V) := ⟨fun W U => W.obj ≤ U.obj⟩

theorem ext {W U : Subvariety V} (h : W.obj = U.obj) : W = U := by
  cases W
  cases U
  congr

/-- Bound the intersection by V even for the empty family. -/
instance : CompleteOrder (Subvariety V) where
  refl W := refl W.obj
  trans h k := CompleteOrder.trans (α := Variety S) h k
  antisymm h k := ext (antisymm (α := Variety S) h k)
  infimum P := ⟨V ⊓ iInf (fun i : Subtype P => i.val.obj),
    (le_meet.mp (refl _)).1⟩
  lower := by
    intro P W h
    exact CompleteOrder.trans (α := Variety S) (le_meet.mp (refl (V ⊓ iInf (fun i : Subtype P => i.val.obj)))).2 (iInf_le (fun i : Subtype P => i.val.obj) ⟨W,h⟩)
  greatest := by
    intro P W h
    exact le_meet.mpr ⟨W.below, le_iInf (f := fun i : Subtype P => i.val.obj) fun i => h i.val i.property⟩

/-- The free quotient has the same operations in the raw and T-model views. -/
def con (W : Subvariety V) : V.relativeCon :=
  let c := V.fcon.inv.push (InvCon.term_lifts _) W.obj.fcon.inv
    (Variety.fcon_dual.mp W.below)
  { r := c.r
    iseqv := c.iseqv
    compatible := c.compatible
    stable := fun f => c.stable ⟨f.toFun,f.map_op⟩ }

def raw (c : V.relativeCon) : InvCon V.fcon.inv.quotientModel where
  r := c.r
  iseqv := c.iseqv
  compatible := c.compatible
  stable f := c.stable ⟨f.toFun,f.map_op⟩

def upstairs (c : V.relativeCon) : FCon S :=
  (V.fcon.inv.pull (raw c)).term

def ofCon (c : V.relativeCon) : Subvariety V where
  obj := (upstairs c).variety
  below := by
    apply Variety.fcon_dual.mpr
    rw [FCon.variety_roundtrip]
    exact V.fcon.inv.le_pull (raw c)

theorem upstairs_order {c d : V.relativeCon} :
    upstairs c ≤ upstairs d ↔ c ≤ d :=
  V.fcon.inv.pull_order (c := raw c) (d := raw d)

@[simp] theorem upstairs_con (W : Subvariety V) : upstairs W.con = W.obj.fcon :=
  FCon.ext (V.fcon.inv.rel_mk (d := W.obj.fcon.inv) (Variety.fcon_dual.mp W.below))

@[simp] theorem left (W : Subvariety V) : ofCon W.con = W := by
  apply ext
  change (upstairs W.con).variety = W.obj
  rw [upstairs_con,Variety.fcon_roundtrip]

@[simp] theorem right (c : V.relativeCon) : (ofCon c).con = c := by
  have h : upstairs (ofCon c).con = upstairs c := by
    rw [upstairs_con]
    exact FCon.variety_roundtrip _
  exact antisymm (upstairs_order.mp (h ▸ refl _ : upstairs (ofCon c).con ≤ upstairs c))
    (upstairs_order.mp (by rw [h]; exact refl _))

theorem order_iff {W U : Subvariety V} : W ≤ U ↔ U.con ≤ W.con := by
  rw [← upstairs_order,upstairs_con,upstairs_con]
  exact Variety.fcon_dual

def duality (V : Variety S) : OrderDuality (Subvariety V) V.relativeCon :=
  ⟨con,ofCon,left,right,order_iff⟩

theorem con_sup {ι : Type v} (f : ι → Subvariety V) :
    (iSup f).con = iInf (fun i => (f i).con) := (duality V).map_sup f
theorem con_inf {ι : Type v} (f : ι → Subvariety V) :
    (iInf f).con = iSup (fun i => (f i).con) := (duality V).map_inf f

theorem con_ofTerm (W : Subvariety V) (p q : TermOn S Nat) :
    W.con.r (Free.ofTerm V.theory.laws p) (Free.ofTerm V.theory.laws q) ↔
      W.obj.fcon.r p q :=
  V.fcon.inv.rel_mk (d := W.obj.fcon.inv) (Variety.fcon_dual.mp W.below) p q

end Subvariety
end Equational
