import UniversalAlgebra.Variety.HSP
import UniversalAlgebra.Order.CompleteOrder

/-! Complete lattices without external dependencies. Families may be empty
and their index type may live in a different universe from the elements. -/
namespace UniversalAlgebra
universe u v w


open Birkhoff CompleteOrder
structure Variety (S : Nat → Type u) where
  members : ClassOf S
  stable : Stable members
structure EqTheory (S : Nat → Type u) where
  laws : Theory S
  closed : Theory.closure laws = laws

variable {S : Nat → Type u} {ι : Type v}
namespace Variety
instance : LE (Variety S) := ⟨fun V W => ∀ A, V.members A → W.members A⟩
def generate (K : ClassOf S) : Variety S := ⟨𝕍 K, stable_hsp K⟩
theorem generate_le {K : ClassOf S} {V : Variety S} :
    generate K ≤ V ↔ ∀ A, K A → V.members A :=
  ⟨fun h A ha => h A (extensive ha), fun h _ => least V.stable h⟩

def intersection (p : Variety S → Prop) : Variety S where
  members A := ∀ V, p V → V.members A
  stable := by
    constructor
    · rintro A ⟨B,hb,f,hf⟩ V hv
      exact V.stable.1 A ⟨B,hb V hv,f,hf⟩
    constructor
    · rintro A ⟨B,hb,f,hf⟩ V hv
      exact V.stable.2.1 A ⟨B,hb V hv,f,hf⟩
    · rintro A ⟨I,B,hb,rfl⟩ V hv
      exact V.stable.2.2 _ ⟨I,B,fun i => hb i V hv,rfl⟩

instance : CompleteOrder (Variety S) where
  refl _ _ h := h
  trans h k A x := k A (h A x)
  antisymm := by
    rintro ⟨V,hv⟩ ⟨W,hw⟩ h k
    have e : V = W := funext fun A => propext ⟨h A,k A⟩
    subst W
    rfl
  infimum := intersection
  lower h _ k := k _ h
  greatest h A ha V hv := h V hv A ha

theorem mem_iInf (f : ι → Variety S) (A : Alg S) :
    (iInf f).members A ↔ ∀ i, (f i).members A := by
  constructor
  · exact fun h i => iInf_le f i A h
  · rintro h _ ⟨i,rfl⟩
    exact h i

theorem sup_eq (f : ι → Variety S) :
    iSup f = generate (fun A => ∃ i, (f i).members A) := by
  apply antisymm
  · exact iSup_le fun i _ h => extensive (K := fun A => ∃ j, (f j).members A) ⟨i,h⟩
  · apply generate_le.mpr
    rintro A ⟨i,h⟩
    exact le_iSup f i A h

def theory (V : Variety S) : EqTheory S :=
  ⟨Id V.members, identities_closed _⟩
end Variety

namespace EqTheory
instance : LE (EqTheory S) := ⟨fun T U => ∀ ⦃n l r⦄, T.laws n l r → U.laws n l r⟩
def generate (T : Theory S) : EqTheory S := ⟨Theory.closure T, Theory.idempotent T⟩
theorem generate_le {T : Theory S} {U : EqTheory S} :
    generate T ≤ U ↔ ∀ ⦃n l r⦄, T n l r → U.laws n l r := by
  constructor
  · exact fun h _ _ _ e => h (Theory.extensive T e)
  · intro h n l r e
    rw [← U.closed]
    exact Theory.monotone h e

def intersection (p : EqTheory S → Prop) : EqTheory S where
  laws n l r := ∀ T, p T → T.laws n l r
  closed := by
    funext n l r
    apply propext
    constructor
    · intro h T ht
      rw [← T.closed]
      exact Theory.monotone (fun ⦃_ _ _⦄ e => e T ht) h
    · exact fun e => Theory.extensive _ e

instance : CompleteOrder (EqTheory S) where
  refl _ _ _ _ h := h
  trans h k _ _ _ x := k (h x)
  antisymm := by
    rintro ⟨T,ht⟩ ⟨U,hu⟩ h k
    have e : T = U := funext fun _ => funext fun _ => funext fun _ =>
      propext ⟨fun x => h x,fun x => k x⟩
    subst U
    rfl
  infimum := intersection
  lower h _ _ _ k := k _ h
  greatest h _ _ _ e T ht := h T ht e

theorem sup_eq (f : ι → EqTheory S) :
    iSup f = generate (fun n l r => ∃ i, (f i).laws n l r) := by
  apply antisymm
  · apply iSup_le
    intro i n l r e
    exact Theory.extensive (fun m a b => ∃ j, (f j).laws m a b) ⟨i,e⟩
  · apply generate_le.mpr
    rintro n l r ⟨i,h⟩
    exact le_iSup f i h

def variety (T : EqTheory S) : Variety S := ⟨Mod T.laws, models_stable _⟩
end EqTheory

@[simp] theorem Variety.roundtrip (V : Variety S) : V.theory.variety = V := by
  have h := (hsp V.members).symm.trans (fixed V.stable)
  exact CompleteOrder.antisymm (fun A => (congrFun h A).mp) (fun A => (congrFun h A).mpr)

@[simp] theorem EqTheory.roundtrip (T : EqTheory S) : T.variety.theory = T := by
  have h := (identities_models T.laws).trans T.closed
  apply CompleteOrder.antisymm
  · change ∀ ⦃n l r⦄, Id (Mod T.laws) n l r → T.laws n l r
    rw [h]
    exact fun _ _ _ e => e
  · change ∀ ⦃n l r⦄, T.laws n l r → Id (Mod T.laws) n l r
    rw [h]
    exact fun _ _ _ e => e

theorem Variety.dual {V W : Variety S} : V ≤ W ↔ W.theory ≤ V.theory := by
  constructor
  · exact fun h _ _ _ e A ha => e A (h A ha)
  · intro h
    have k : V ≤ W.theory.variety := Birkhoff.galois.mpr h
    rwa [Variety.roundtrip] at k
end UniversalAlgebra
