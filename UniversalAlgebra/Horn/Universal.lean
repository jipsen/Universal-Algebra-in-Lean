import UniversalAlgebra.Horn.Diagram

namespace UniversalAlgebra.Horn
universe s r u
variable {L : Signature.{s,r}} {K : ClassOf.{s,r,max s r u} L} {M : Obj.{s,r,max s r u} L}

def universalLaws (K : ClassOf L) : Universal L :=
  ⟨Laws K,fun d => ∀ B, K B → Avoid B d⟩

def nonemptyProducts (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L :=
  fun A => ∃ (I : Type u) (B : I → Obj.{s,r,u} L),
    Nonempty I ∧ (∀ i, K (B i)) ∧ A = pi B

theorem into_ultra (h : (universalLaws K).Models M) :
    ∃ B, ℙᵤ K B ∧ Nonempty (Hom M B) := by
  have loc (l : List (Row M)) : ∃ B, K B ∧ ∃ g : M → B, ∀ w ∈ l, Row.OK B g w := by
    obtain ⟨m,e,d,k⟩ := TermOn.finiteCodes (l.flatMap Row.support)
    let c : Denial L := ⟨m,l.map (Row.code e)⟩
    apply Classical.byContradiction
    intro bad
    have law : (universalLaws K).forbidden c := by
      intro B b ρ g
      exact bad ⟨B,b,ρ ∘ e,fun w t => (Row.eval_code e ρ w).mp
        (g _ (List.mem_map.mpr ⟨w,t,rfl⟩))⟩
    apply h.2 c law d
    intro t ht
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp ht
    exact Row.realize e d w fun x hx => k x (List.mem_flatMap.mpr ⟨w,g,hx⟩)
  obtain ⟨U,B,b,g,_,row⟩ := IndexFilter.realizeDiagram K
    (fun D (_ : M → D) => True) (fun D f (w : Row M) => Row.OK D f w) (by
      intro l
      obtain ⟨D,k,f,g⟩ := loc l
      exact ⟨D,k,f,trivial,g⟩)
  exact ⟨_,⟨_,B,U,b,rfl⟩,⟨diagramHom U B g row⟩⟩

theorem universal_generated (K : ClassOf.{s,r,max s r u} L) :
    𝕊 (nonemptyProducts (ℙᵤ K)) = (universalLaws K).Models := by
  funext A
  apply propext
  constructor
  · rintro ⟨_,⟨J,B,⟨i⟩,k,rfl⟩,f,g⟩
    refine ⟨preserve (K := K) ⟨_,⟨J,B,k,rfl⟩,f,g⟩,?_⟩
    intro d t
    apply avoid_sub ((proj B i).comp f)
    obtain ⟨I,D,U,m,e⟩ := k i
    rw [e]
    exact ultra_avoid U D fun j => t _ (m j)
  intro h
  obtain ⟨E,b,⟨g⟩⟩ := into_ultra h
  let J := {a : Fact L A // ¬ A.trueAt a}
  have sep := separates_ultra (K := K) (M := A) h.1
  obtain ⟨B,k⟩ := Classical.skolem.mp (fun i : J => sep _ i.property)
  obtain ⟨f,t⟩ := Classical.skolem.mp (fun i => (k i).2)
  let D : Option J → Obj L := fun o => o.elim E B
  let p : ∀ i, Hom A (D i) := fun i => match i with
    | none => g
    | some j => f j
  refine ⟨_,⟨_,D,⟨none⟩,?_,rfl⟩,lift p,(Hom.embeds_iff _).mpr ?_⟩
  · rintro (_|j)
    · exact b
    · exact (k j).1
  intro a z
  apply Classical.byContradiction
  intro n
  have e := (pi_fact D _).mp z (some ⟨a,n⟩)
  rw [Fact.map_map] at e
  exact t ⟨a,n⟩ e
end UniversalAlgebra.Horn
