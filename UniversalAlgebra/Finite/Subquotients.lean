import UniversalAlgebra.Finite.HSOrder
namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u} {A : Alg S}
namespace Table
variable (D : Table S)

def sections (c : Checks S) : List (Table S) :=
  (D.domains c).items.flatMap fun p =>
    ((D.sub p).canonical c).map fun q => (D.sub p).quotient q

theorem sound {c : Checks S} {E} (h : E ∈ D.sections c) : HS E.alg D.alg := by
  obtain ⟨p,_,g⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp g
  let d := (D.sub p).con q
  exact ⟨_,D.inclusion p,fun _ _ e => Subtype.ext e,d.mkQ,d.mkQ_surjective⟩

theorem onto_sub (h : HS A D.alg) :
    ∃ p : D.Domain, ∃ l : Algebra.Hom (D.sub p).alg A, ∀ z, ∃ x, l x = z := by
  classical
  obtain ⟨C,j,hj,f,hf⟩ := h
  let P := fun x : D => ∃ y, j y = x
  let p := fun x => decide (P x)
  have closed : D.StableSet p := by
    intro i x k
    have e : ∀ t, ∃ y, j y = x t := fun t => of_decide_eq_true (k t)
    obtain ⟨z,hz⟩ := Classical.skolem.mp e
    apply decide_eq_true
    exact ⟨_,(j.map_op i.2 z).trans (congrArg (D.op i.2) (funext hz))⟩
  let d : D.Domain := ⟨p,closed⟩
  let g : Algebra.Hom C (D.sub d).alg := {
    toFun := fun x => ⟨j x,decide_eq_true (show P (j x) from ⟨x,rfl⟩)⟩
    map_op := fun {_} op x => Subtype.ext (j.map_op op x) }
  have onto : ∀ x, ∃ y, g y = x := by
    intro x
    obtain ⟨y,k⟩ := (of_decide_eq_true x.property : P x.val)
    exact ⟨y,Subtype.ext k⟩
  let e := Iso.ofBijective g (fun _ _ r => hj (congrArg (D.inclusion d).toFun r)) onto
  let l := f.comp e.inv
  have lo : ∀ z, ∃ x, l x = z := by
    intro z
    obtain ⟨y,rfl⟩ := hf z
    exact ⟨e.hom y,congrArg f.toFun (e.inv_hom_apply y)⟩
  exact ⟨d,l,lo⟩

theorem complete (c : Checks S) (h : HS A D.alg) :
    ∃ E ∈ D.sections c, Same A E.alg := by
  obtain ⟨d,l,lo⟩ := D.onto_sub h
  obtain ⟨q,hq,k⟩ := (D.sub d).canonical_cover c l.ker
  refine ⟨(D.sub d).quotient q,List.mem_flatMap.mpr
    ⟨d,(D.domains c).covers _,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,?_⟩
  change Nonempty (Iso A.model ((D.sub d).con q).quotientModel)
  rw [k]
  exact ⟨(l.firstIso lo).symm⟩

def sameTest (E : Table S) (c : Checks S) : Decidable (Same D.alg E.alg) := by
  letI := D.eq
  letI := E.eq
  let P := fun f : Algebra.Hom D.alg E.alg =>
    (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)
  haveI : DecidablePred P := by
    intro f
    haveI : Decidable (∀ x y, f x = f y → x = y) :=
      @Enum.all _ D.el _ fun _ => D.el.all _
    haveI : Decidable (∀ y, ∃ x, f x = y) :=
      @Enum.all _ E.el _ fun _ => D.el.some _
    unfold P
    exact inferInstance
  letI := (D.homs E c).some P
  apply decidable_of_iff (∃ f, P f)
  constructor
  · rintro ⟨f,i,o⟩
    exact ⟨Iso.ofBijective f (fun x y => i x y) o⟩
  · rintro ⟨e⟩
    refine ⟨e.hom,fun x y h => ?_,fun y => ⟨e.inv y,e.hom_inv_apply y⟩⟩
    exact (e.inv_hom_apply x).symm.trans
      ((congrArg e.inv.toFun h).trans (e.inv_hom_apply y))

def hsTest (E : Table S) (c : Checks S) : Decidable (HS D.alg E.alg) := by
  letI := D.eq
  let P := fun p : E.Domain => ∃ l : Algebra.Hom (E.sub p).alg D.alg, ∀ z, ∃ x, l x = z
  haveI : DecidablePred P := by
    intro p
    refine @Enum.some _ ((E.sub p).homs D c) _ ?_
    intro l
    refine @Enum.all _ D.el _ ?_
    intro z
    exact (E.sub p).el.some _
  letI := (E.domains c).some P
  exact decidable_of_iff (∃ p, P p)
    ⟨fun ⟨p,l,g⟩ => ⟨_,E.inclusion p,fun _ _ e => Subtype.ext e,l,g⟩,E.onto_sub⟩

def isSI (c : Checks S) : Bool := @decide _ (D.siTest c)
theorem isSI_iff (c : Checks S) : D.isSI c = true ↔ SI D.alg.model := by
  letI := D.siTest c
  exact decide_eq_true_iff

def leHS (E : Table S) (c : Checks S) : Bool := @decide _ (D.hsTest E c)
theorem leHS_iff (E : Table S) (c : Checks S) : D.leHS E c = true ↔ HS D.alg E.alg := by
  letI := D.hsTest E c
  exact decide_eq_true_iff

end Table
end UniversalAlgebra.Search
