import UniversalAlgebra.Universal.Representation
import UniversalAlgebra.Horn.Finite

namespace UniversalAlgebra.Horn.Finite
open Search
variable {L : Signature.{0,0}} (D : Table L)

def universalTest (c : UniversalClause L) : Decidable (UC.Holds D.obj c) := by
  refine @Enum.all _ (D.el.tuples c.n) _ fun ρ => ?_
  letI := atomTest D ρ
  unfold UC.At
  exact inferInstance

def theoryTest (cs : List (UniversalClause L)) :
    Decidable (UC.Models (fun c => c ∈ cs) D.obj) :=
  @List.decidableBAll _ (UC.Holds D.obj) (universalTest D) cs

def rows (s : Alphabet L) : Enum (Row D.obj) := by
  let P := fun a : Slot L.Rel D.obj => D.obj.rel a.2.1 a.2.2
  letI : DecidablePred P := fun a => D.test _ _
  let R := (slots s.rels D.el).select P
  let F := slots s.funcs D.el
  refine ⟨(F.items.map fun a => .op a.2.1 a.2.2) ++
    (R.items.map fun a => .rel a.val.2.1 a.val.2.2 a.property),?_⟩
  rintro (⟨f,t⟩|⟨p,t,h⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨_,f,t⟩,F.covers _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨⟨_,p,t⟩,h⟩,R.covers _,rfl⟩)

def facts (s : Alphabet L) : Enum (Fact L D.obj) := by
  let R := slots s.rels D.el
  refine ⟨(D.el.items.flatMap fun x => D.el.items.map fun y => .eq x y) ++
    (R.items.map fun a => .rel a.2.1 a.2.2),?_⟩
  rintro (⟨x,y⟩|⟨p,t⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,D.el.covers _,
      List.mem_map.mpr ⟨y,D.el.covers _,rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨_,p,t⟩,R.covers _,rfl⟩)

def negatives (s : Alphabet L) : Enum (UC.Negative D.obj) := by
  haveI : DecidablePred D.obj.trueAt := by
    rintro (⟨x,y⟩|⟨p,t⟩)
    · exact D.eq x y
    · exact D.test p t
  exact (facts D s).select (fun a => ¬ D.obj.trueAt a)

theorem universal_iff (s : Alphabet L) (K : ClassOf.{0,0,0} L) :
    𝕌 K D.obj ↔ 𝕊 K D.obj := by
  rw [UC.generated]
  constructor
  · intro h
    obtain ⟨B,b,g,p,q⟩ := UC.localMap h (rows D s).items (negatives D s).items
    let f : Hom D.obj B := ⟨⟨g,fun {_} op t => p (.op op t) ((rows D s).covers _)⟩,
      fun {_} r t e => p (.rel r t e) ((rows D s).covers _)⟩
    exact ⟨B,b,f,f.embeds_iff.mpr fun a e => Classical.byContradiction
      fun n => q ⟨a,n⟩ ((negatives D s).covers _) e⟩
  · rintro ⟨B,b,f,e⟩ c l
    exact UC.sub f e (l B b)

def family (ds : List (Table L)) : ClassOf.{0,0,0} L := fun A => ∃ E ∈ ds, E.obj = A

def membership (s : Alphabet L) (ds : List (Table L)) : Decidable (𝕌 (family ds) D.obj) := by
  rw [universal_iff D s]
  haveI : Decidable (∃ E ∈ ds, ∃ f : Hom D.obj E.obj, f.Embeds) :=
    @List.decidableBEx _ _ (fun E => embedTest D E s) ds
  refine decidable_of_iff (∃ E ∈ ds, ∃ f : Hom D.obj E.obj, f.Embeds) ?_
  constructor
  · rintro ⟨E,t,f,e⟩
    exact ⟨_,⟨E,t,rfl⟩,f,e⟩
  · rintro ⟨_,⟨E,t,rfl⟩,f,e⟩
    exact ⟨E,t,f,e⟩
end UniversalAlgebra.Horn.Finite
