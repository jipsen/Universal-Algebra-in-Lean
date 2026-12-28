import UniversalAlgebra.Variety.FullyInvariant
namespace UniversalAlgebra
open CompleteOrder Birkhoff
universe u v w

/-- An order-reversing bijection, with a specified inverse. -/
structure OrderDuality (α : Type u) (β : Type v) [LE α] [LE β] where
  toFun : α → β
  invFun : β → α
  left : ∀ a, invFun (toFun a) = a
  right : ∀ b, toFun (invFun b) = b
  order : ∀ {a b}, a ≤ b ↔ toFun b ≤ toFun a

namespace OrderDuality
variable {α : Type u} {β : Type v} [LE α] [LE β] (D : OrderDuality α β)
def symm : OrderDuality β α where
  toFun := D.invFun
  invFun := D.toFun
  left := D.right
  right := D.left
  order := by
    intro a b
    rw [D.order (a := D.invFun b),D.right,D.right]

variable [CompleteOrder α] [CompleteOrder β] {ι : Type w}
theorem map_sup (f : ι → α) : D.toFun (iSup f) = iInf (D.toFun ∘ f) := by
  apply antisymm
  · exact le_iInf fun i => D.order.mp (le_iSup f i)
  · let b := iInf (D.toFun ∘ f)
    have k : iSup f ≤ D.invFun b := by
      apply iSup_le
      intro i
      apply D.order.mpr
      rw [D.right]
      exact iInf_le (D.toFun ∘ f) i
    have h := D.order.mp k
    rwa [D.right] at h

theorem map_inf (f : ι → α) : D.toFun (iInf f) = iSup (D.toFun ∘ f) := by
  apply antisymm
  · let b := iSup (D.toFun ∘ f)
    have k : D.invFun b ≤ iInf f := by
      apply le_iInf
      intro i
      apply D.order.mpr
      rw [D.right]
      exact le_iSup (D.toFun ∘ f) i
    have h := D.order.mp k
    rwa [D.right] at h
  · exact iSup_le fun i => D.order.mp (iInf_le f i)
end OrderDuality

def theoryDuality (S : Nat → Type u) : OrderDuality (Variety S) (EqTheory S) :=
  ⟨Variety.theory,EqTheory.variety,Variety.roundtrip,EqTheory.roundtrip,Variety.dual⟩

def congruenceDuality (S : Nat → Type u) : OrderDuality (Variety S) (FCon S) :=
  ⟨Variety.fcon,FCon.variety,Variety.fcon_roundtrip,FCon.variety_roundtrip,
    Variety.fcon_dual⟩

variable {S : Nat → Type u} {ι : Type v}
theorem Variety.fcon_sup (f : ι → Variety S) :
    (iSup f).fcon = iInf (fun i => (f i).fcon) :=
  (congruenceDuality S).map_sup f

theorem Variety.fcon_inf (f : ι → Variety S) :
    (iInf f).fcon = iSup (fun i => (f i).fcon) :=
  (congruenceDuality S).map_inf f

theorem Variety.theory_sup (f : ι → Variety S) :
    (iSup f).theory = iInf (fun i => (f i).theory) :=
  (theoryDuality S).map_sup f

theorem Variety.theory_inf (f : ι → Variety S) :
    (iInf f).theory = iSup (fun i => (f i).theory) :=
  (theoryDuality S).map_inf f

theorem EqTheory.fcon_sup (f : ι → EqTheory S) :
    (iSup f).fcon = iSup (fun i => (f i).fcon) := by
  have e := (congruenceDuality S).map_inf (EqTheory.variety ∘ f)
  have k : iSup f = (iInf (EqTheory.variety ∘ f)).theory := by
    exact ((theoryDuality S).map_inf (EqTheory.variety ∘ f) |>.trans
      (congrArg iSup (funext fun i => (f i).roundtrip))).symm
  rw [k]
  exact e.trans (congrArg iSup (funext fun i => congrArg EqTheory.fcon (f i).roundtrip))

theorem EqTheory.fcon_inf (f : ι → EqTheory S) :
    (iInf f).fcon = iInf (fun i => (f i).fcon) := by
  have e := (congruenceDuality S).map_sup (EqTheory.variety ∘ f)
  have k : iInf f = (iSup (EqTheory.variety ∘ f)).theory := by
    exact ((theoryDuality S).map_sup (EqTheory.variety ∘ f) |>.trans
      (congrArg iInf (funext fun i => (f i).roundtrip))).symm
  rw [k]
  exact e.trans (congrArg iInf (funext fun i => congrArg EqTheory.fcon (f i).roundtrip))

/-- Direct semantic description of the congruence of a variety. -/
theorem Variety.related_iff (V : Variety S) (p q : TermOn S Nat) :
    V.fcon.r p q ↔ ∀ B, V.members B → ∀ ρ : Nat → B,
      @TermOn.eval S Nat _ B.model.ops ρ p = @TermOn.eval S Nat _ B.model.ops ρ q :=
  kernel_iff _ p q

theorem Variety.top_mem (A : Alg S) : (top : Variety S).members A :=
  le_top (generate (fun B => B = A)) A (extensive (K := fun B => B = A) rfl)

theorem Variety.bot_mem (A : Alg S) :
    (bot : Variety S).members A ↔ ∀ x y : A, x = y := by
  constructor
  · intro h x y
    have k := bot_le (generate (fun _ : Alg S => False)) A h
    have m := hsp_iff.mp k
    let ρ : Fin 2 → A := Fin.cases x (fun _ => y)
    exact @Models.holds S (Id (fun _ => False)) _ A.model.ops m 2
      (.var 0) (.var 1) (fun _ h => False.elim h) ρ
  · intro h
    apply least (bot : Variety S).stable (K := (bot : Variety S).members) (fun _ e => e)
    exact representation (@Models.mk S _ _ A.model.ops (fun {_ _ _} _ _ => h _ _))
end UniversalAlgebra

namespace UniversalAlgebra
open CompleteOrder
universe u
variable {S : Nat → Type u}
def FCon.diagonal (S : Nat → Type u) : FCon S where
  r := Eq
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible f _ _ h := congrArg (TermOn.app f) (funext h)
  stable f _ _ h := congrArg f.toFun h

theorem FCon.bot_iff (p q : TermOn S Nat) : (⊥ : FCon S).r p q ↔ p = q :=
  ⟨fun h => bot_le (diagonal S) h,fun h => h ▸ (bot : FCon S).iseqv.refl p⟩

theorem FCon.top_rel (p q : TermOn S Nat) : (⊤ : FCon S).r p q := by
  let total : FCon S := {
    r := fun _ _ => True
    iseqv := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    compatible := fun {_} _ _ _ _ => trivial
    stable := fun _ {_ _} _ => trivial }
  exact le_top total (show total.r p q from trivial)

theorem Variety.top_fcon : (⊤ : Variety S).fcon = ⊥ := by
  apply antisymm _ (bot_le _)
  have h := Variety.fcon_dual.mp (le_top (⊥ : FCon S).variety)
  rwa [FCon.variety_roundtrip] at h

theorem Variety.bot_fcon : (⊥ : Variety S).fcon = ⊤ := by
  apply antisymm (le_top _)
  have h := Variety.fcon_dual.mp (bot_le (⊤ : FCon S).variety)
  rwa [FCon.variety_roundtrip] at h
end UniversalAlgebra
