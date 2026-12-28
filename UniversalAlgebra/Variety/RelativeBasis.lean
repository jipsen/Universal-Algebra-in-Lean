import UniversalAlgebra.Order.Algebraicity
import UniversalAlgebra.Variety.Subvariety

/-! Relative finite bases add finitely many identities to an arbitrary base.
No finite basis for the base variety is required. -/
namespace UniversalAlgebra.Subvariety
open CompleteOrder
universe u v
variable {S : Nat → Type u} {V : Variety S}

def restrictTo (V U : Variety S) : Subvariety V :=
  ⟨V ⊓ U,(le_meet.mp (refl _)).1⟩

theorem restrict_iff {W : Subvariety V} {U : Variety S} :
    W ≤ restrictTo V U ↔ W.obj ≤ U :=
  ⟨fun h => (le_meet.mp h).2,fun h => le_meet.mpr ⟨W.below,h⟩⟩

theorem restrict_coCompact (V U : Variety S) (h : CoCompact.{u+1,v} U) :
    CoCompact.{u+1,v} (restrictTo V U) := by
  intro I f hf
  let g : Option I → Variety S := fun i => match i with
    | none => V
    | some j => (f j).obj
  let W : Subvariety V := ⟨iInf g,iInf_le g none⟩
  have k : W ≤ iInf f := le_iInf fun i => iInf_le g (some i)
  have b : iInf g ≤ U := restrict_iff.mp (CompleteOrder.trans k hf)
  obtain ⟨M,hm⟩ := h g b
  refine ⟨M.filterMap id,fun Y hy => restrict_iff.mpr (hm Y.obj ?_)⟩
  intro i hi
  cases i with
  | none => exact Y.below
  | some j => exact hy j (List.mem_filterMap.mpr ⟨some j,hi,rfl⟩)

def fragment (W : Subvariety V) (L : List W.obj.theory.laws.Axiom) : Subvariety V :=
  restrictTo V (W.obj.theory.fragment L).variety

def FiniteBasis (W : Subvariety V) : Prop := ∃ L, W.fragment L = W

theorem fragment_iff {W Y : Subvariety V} (L : List W.obj.theory.laws.Axiom) :
    Y ≤ W.fragment L ↔ ∀ a ∈ L, Y.obj.theory.laws a.arity a.lhs a.rhs := by
  rw [fragment,restrict_iff,Variety.dual,EqTheory.roundtrip,EqTheory.fragment_le]

theorem below_fragment (W : Subvariety V) (L : List W.obj.theory.laws.Axiom) :
    W ≤ W.fragment L := (fragment_iff L).mpr fun a _ => a.proof

theorem inf_fragments (W : Subvariety V) : iInf W.fragment = W := by
  apply antisymm _ (le_iInf W.below_fragment)
  apply Variety.dual.mpr
  intro n l r e
  let a : W.obj.theory.laws.Axiom := ⟨n,l,r,e⟩
  exact (fragment_iff [a]).mp (iInf_le W.fragment [a]) a (by simp)

theorem fragment_coCompact (W : Subvariety V) (L : List W.obj.theory.laws.Axiom) :
    CoCompact.{u+1,v} (W.fragment L) := by
  apply restrict_coCompact
  apply ((theoryDuality S).coCompact_iff _).mpr
  change Compact.{u,v} (W.obj.theory.fragment L).variety.theory
  rw [EqTheory.roundtrip]
  exact EqTheory.fragment_compact _ _

theorem coCompact_iff (W : Subvariety V) :
    CoCompact.{u+1,max u v} W ↔ W.FiniteBasis := by
  constructor
  · intro h
    let f : ULift.{v} (List W.obj.theory.laws.Axiom) → Subvariety V :=
      fun i => W.fragment i.down
    have k : iInf f ≤ W := by
      apply CompleteOrder.trans (b := iInf W.fragment)
      · exact le_iInf fun L => iInf_le f (ULift.up L)
      · rw [inf_fragments]; exact refl _
    obtain ⟨M,hM⟩ := h f k
    let L := M.flatMap ULift.down
    refine ⟨L,antisymm (hM _ ?_) (W.below_fragment L)⟩
    intro i hi
    apply (fragment_iff i.down).mpr
    intro a ha
    exact (fragment_iff L).mp (refl (W.fragment L)) a (List.mem_flatMap.mpr ⟨i,hi,ha⟩)
  · rintro ⟨L,e⟩
    exact e ▸ W.fragment_coCompact L

theorem dually_algebraic (V : Variety S) : DuallyAlgebraic.{u+1,u} (Subvariety V) :=
  fun W => ⟨_,W.fragment,W.fragment_coCompact,W.inf_fragments⟩

theorem con_compact_iff (c : V.relativeCon) :
    Compact.{u,max u v} c ↔ (ofCon c).FiniteBasis := by
  have e := ((duality V).coCompact_iff (ofCon c)).symm.trans
    (coCompact_iff.{u,v} (ofCon c))
  change Compact.{u,max u v} (ofCon c).con ↔ _ at e
  rwa [right] at e

theorem con_algebraic (V : Variety S) : Algebraic.{u,u} V.relativeCon := by
  intro c
  let W := ofCon c
  refine ⟨_,fun i => (W.fragment i).con,?_,?_⟩
  · exact fun i => ((duality V).coCompact_iff _).mp (W.fragment_coCompact i)
  · exact (con_inf W.fragment).symm.trans
      ((congrArg con W.inf_fragments).trans (right c))
end UniversalAlgebra.Subvariety
