import UniversalAlgebra.Variety.Duality
import UniversalAlgebra.Logic.Compactness

/-! Algebraicity and its dual. The finite subcover condition is expressed
using upper bounds of the selected list, so no decidable equality is needed.
The index universe v can be chosen independently of the lattice. -/
namespace UniversalAlgebra
open CompleteOrder Birkhoff
universe u v w
namespace CompleteOrder
variable {α : Type u} [LE α] [CompleteOrder α]

def Compact (x : α) : Prop :=
  ∀ {I : Type v} (f : I → α), x ≤ iSup f →
    ∃ L : List I, ∀ y : α, (∀ i ∈ L, f i ≤ y) → x ≤ y

def CoCompact (x : α) : Prop :=
  ∀ {I : Type v} (f : I → α), iInf f ≤ x →
    ∃ L : List I, ∀ y : α, (∀ i ∈ L, y ≤ f i) → y ≤ x

def Algebraic (α : Type u) [LE α] [CompleteOrder α] : Prop :=
  ∀ x : α, ∃ (I : Type v) (f : I → α), (∀ i, Compact.{u,v} (f i)) ∧ iSup f = x

def DuallyAlgebraic (α : Type u) [LE α] [CompleteOrder α] : Prop :=
  ∀ x : α, ∃ (I : Type v) (f : I → α), (∀ i, CoCompact.{u,v} (f i)) ∧ iInf f = x
end CompleteOrder

namespace OrderDuality
variable {α : Type u} {β : Type v} [LE α] [LE β] [CompleteOrder α] [CompleteOrder β]
variable (D : OrderDuality α β)

theorem coCompact_iff (x : α) :
    CoCompact.{u,w} x ↔ Compact.{v,w} (D.toFun x) := by
  constructor
  · intro hx I f h
    have eq : D.toFun (iInf (D.invFun ∘ f)) = iSup f :=
      (D.map_inf _).trans (congrArg iSup (funext fun i => D.right (f i)))
    rw [← eq] at h
    obtain ⟨L,k⟩ := hx _ (D.order.mpr h)
    refine ⟨L,fun y hy => ?_⟩
    have r := D.order.mp (k (D.invFun y) (fun i hi => D.symm.order.mp (hy i hi)))
    rwa [D.right] at r
  · intro hx I f h
    have k := D.order.mp h
    rw [D.map_inf] at k
    obtain ⟨L,g⟩ := hx _ k
    exact ⟨L,fun y hy => D.order.mpr (g _ fun i hi => D.order.mp (hy i hi))⟩

include D in
theorem dual_algebraic (h : Algebraic.{v,w} β) : DuallyAlgebraic.{u,w} α := by
  intro x
  obtain ⟨I,f,hf,e⟩ := h (D.toFun x)
  refine ⟨I,D.invFun ∘ f,?_,?_⟩
  · intro i
    apply (D.coCompact_iff _).mpr
    change Compact.{v,w} (D.toFun (D.invFun (f i)))
    rw [D.right]
    exact hf i
  · exact (D.symm.map_sup f).symm.trans ((congrArg D.invFun e).trans (D.left x))
end OrderDuality

namespace EqTheory
variable {S : Nat → Type u} {T : EqTheory S} {I : Type v}

def fragment (T : EqTheory S) (L : List T.laws.Axiom) : EqTheory S :=
  generate (T.laws.fromList L)

def FiniteBasis (T : EqTheory S) : Prop := ∃ L, T.fragment L = T

theorem fragment_le (L : List T.laws.Axiom) {U : EqTheory S} :
    T.fragment L ≤ U ↔ ∀ a ∈ L, U.laws a.arity a.lhs a.rhs := by
  rw [fragment,generate_le]
  constructor
  · exact fun h a ha => h ⟨a.proof,ha⟩
  · rintro h n l r ⟨e,he⟩
    exact h ⟨n,l,r,e⟩ he

theorem fragment_below (T : EqTheory S) (L : List T.laws.Axiom) : T.fragment L ≤ T :=
  generate_le.mpr (T.laws.fromList_le L)

theorem sup_fragments (T : EqTheory S) : iSup T.fragment = T := by
  apply antisymm (iSup_le T.fragment_below)
  intro n l r e
  let a : T.laws.Axiom := ⟨n,l,r,e⟩
  exact (fragment_le [a]).mp (le_iSup T.fragment [a]) a (by simp)

/-- One equation in a join needs only finitely many of the input theories. -/
theorem finite_witness (f : I → EqTheory S) {n} {l r : Term S n}
    (e : (iSup f).laws n l r) :
    ∃ L : List I, ∀ U : EqTheory S, (∀ i ∈ L, f i ≤ U) → U.laws n l r := by
  rw [sup_eq] at e
  let R : Theory S := fun m a b => ∃ i, (f i).laws m a b
  obtain ⟨M,hM⟩ := (Theory.closure_finite (T := R)).mp e
  let pick : R.Axiom → I := fun a => Classical.choose a.proof
  refine ⟨M.map pick,fun U hu => ?_⟩
  rw [← U.closed]
  apply Theory.monotone (T := R.fromList M) _ hM
  rintro m a b ⟨h,hh⟩
  let z : R.Axiom := ⟨m,a,b,h⟩
  exact hu (pick z) (List.mem_map.mpr ⟨z,hh,rfl⟩) (Classical.choose_spec h)

theorem fragment_compact (T : EqTheory S) (L : List T.laws.Axiom) :
    Compact.{u,v} (T.fragment L) := by
  intro I f h
  replace h := (fragment_le L).mp h
  induction L with
  | nil => exact ⟨[],fun _ _ => (fragment_le []).mpr (by simp)⟩
  | cons a L ih =>
    obtain ⟨M,hm⟩ := finite_witness f (h a (by simp))
    obtain ⟨N,hn⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨M ++ N,fun U hu => (fragment_le _).mpr ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hm U (fun i hi => hu i (List.mem_append.mpr (.inl hi)))
    · exact (fragment_le L).mp (hn U (fun i hi => hu i (List.mem_append.mpr (.inr hi)))) b hb

theorem compact_of_basis (h : T.FiniteBasis) : Compact.{u,v} T := by
  obtain ⟨L,e⟩ := h
  exact e ▸ fragment_compact T L

theorem basis_of_compact (h : Compact.{u,max u v} T) : T.FiniteBasis := by
  let f : ULift.{v} (List T.laws.Axiom) → EqTheory S := fun i => T.fragment i.down
  have k : T ≤ iSup f := by
    apply CompleteOrder.trans (b := iSup T.fragment)
    · rw [sup_fragments]; exact refl _
    · exact iSup_le fun L => le_iSup f (ULift.up L)
  obtain ⟨M,hM⟩ := h f k
  let L := M.flatMap ULift.down
  refine ⟨L,antisymm (T.fragment_below L) (hM _ ?_)⟩
  intro i hi
  apply (fragment_le i.down).mpr
  intro a ha
  exact (fragment_le L).mp (refl (T.fragment L)) a (List.mem_flatMap.mpr ⟨i,hi,ha⟩)

theorem compact_iff : Compact.{u,max u v} T ↔ T.FiniteBasis :=
  ⟨basis_of_compact,compact_of_basis⟩

theorem algebraic (S : Nat → Type u) : Algebraic.{u,u} (EqTheory S) :=
  fun T => ⟨_,T.fragment,T.fragment_compact,T.sup_fragments⟩
end EqTheory

namespace Variety
variable {S : Nat → Type u}
def FiniteBasis (V : Variety S) := V.theory.FiniteBasis

theorem coCompact_iff (V : Variety S) :
    CoCompact.{u+1,max u v} V ↔ V.FiniteBasis :=
  ((theoryDuality S).coCompact_iff V).trans EqTheory.compact_iff

theorem dually_algebraic (S : Nat → Type u) :
    DuallyAlgebraic.{u+1,u} (Variety S) :=
  (theoryDuality S).dual_algebraic (EqTheory.algebraic S)
end Variety
end UniversalAlgebra
