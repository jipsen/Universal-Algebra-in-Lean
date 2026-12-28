import UniversalAlgebra.Finite.FiniteSearch
import UniversalAlgebra.Malcev.FiniteJonsson
namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u} {A B C : Alg S}

def HS (A B : Alg S) := ∃ D : Alg S, ∃ j : Algebra.Hom D B,
  (∀ ⦃x y⦄, j x = j y → x = y) ∧ ∃ f : Algebra.Hom D A, ∀ y, ∃ x, f x = y
def Same (A B : Alg S) := Nonempty (Iso A.model B.model)
theorem Same.refl (A : Alg S) : Same A A :=
  ⟨⟨Hom.id _,Hom.id _,rfl,rfl⟩⟩
theorem Same.symm (h : Same A B) : Same B A := h.elim fun e => ⟨e.symm⟩
theorem Same.trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  exact ⟨Iso.ofInverse (f.hom.comp e.hom) (e.inv.toFun ∘ f.inv.toFun)
    (by intro x; simp) (by intro x; simp)⟩
theorem Same.hs (h : Same A B) : HS A B := by
  obtain ⟨e⟩ := h
  exact ⟨B,Hom.id _,fun _ _ k => k,e.inv,fun y => ⟨e.hom y,e.inv_hom_apply y⟩⟩
theorem HS.refl (A : Alg S) : HS A A := (Same.refl A).hs

theorem HS.trans (h : HS A B) (k : HS B C) : HS A C := by
  obtain ⟨D,j,hj,f,hf⟩ := h
  obtain ⟨E,l,hl,g,hg⟩ := k
  let P := fun z : D.carrier × E.carrier => j z.1 = g z.2
  let M := D.model.prod E.model
  have hp : @Closed _ _ M.ops P := by
    intro n op x hx
    exact (j.map_op op (Prod.fst ∘ x)).trans
      ((congrArg (@Ops.act S _ B.model.ops n op) (funext hx)).trans
      (g.map_op op (Prod.snd ∘ x)).symm)
  let F : Alg S := ⟨_,M.sub P hp⟩
  let r : Algebra.Hom F D := ⟨fun z => z.val.1,fun {_} _ _ => rfl⟩
  let t : Algebra.Hom F E := ⟨fun z => z.val.2,fun {_} _ _ => rfl⟩
  refine ⟨F,l.comp t,?_,f.comp r,?_⟩
  · intro x y e
    have b := hl (x := t x) (y := t y) e
    exact Subtype.ext (Prod.ext (hj (x.property.trans
      ((congrArg g.toFun b).trans y.property.symm))) b)
  · intro x
    obtain ⟨d,rfl⟩ := hf x
    obtain ⟨e,he⟩ := hg (j d)
    exact ⟨⟨(d,e),he.symm⟩,rfl⟩

theorem HS.closed (h : HS A B) {V : Variety S} (hb : V.members B) : V.members A := by
  obtain ⟨D,j,k,f,g⟩ := h
  exact V.stable.1 _ ⟨D,V.stable.2.1 _ ⟨B,hb,j,k⟩,f,g⟩

theorem hs_iff {K : ClassOf S} : ℍ (𝕊 K) A ↔ ∃ B, K B ∧ HS A B := by
  constructor
  · rintro ⟨D,⟨B,k,j,g⟩,f,h⟩
    exact ⟨B,k,D,j,g,f,h⟩
  · rintro ⟨B,k,D,j,g,f,h⟩
    exact ⟨D,⟨B,k,j,g⟩,f,h⟩

theorem HS.inject (h : HS A B) : ∃ i : A → B, ∀ ⦃x y⦄, i x = i y → x = y := by
  obtain ⟨D,j,k,f,g⟩ := h
  obtain ⟨s,l⟩ := Classical.skolem.mp g
  exact ⟨j.toFun ∘ s,fun x y e => (l x).symm.trans
    ((congrArg f.toFun (k e)).trans (l y))⟩

theorem HS.antisymm (h : HS A B) (k : HS B A) (fin : Nonempty (Enum B.carrier)) :
    Same A B := by
  obtain ⟨e⟩ := fin
  obtain ⟨i,hi⟩ := k.inject
  obtain ⟨D,j,hj,f,hf⟩ := h
  obtain ⟨s,hs⟩ := Classical.skolem.mp hf
  have si : ∀ ⦃x y⦄, s x = s y → x = y :=
    fun x y g => (hs x).symm.trans ((congrArg f.toFun g).trans (hs y))
  have onto := e.inj_onto (fun b => j (s (i b))) fun _ _ g => hi (si (hj g))
  have jo : ∀ b, ∃ d, j d = b := by
    intro b
    obtain ⟨z,g⟩ := onto b
    exact ⟨_,g⟩
  have inv (d : D) : s (f d) = d := by
    obtain ⟨z,g⟩ := onto (j d)
    have l := hj g
    rw [← l,hs]
  have fi : ∀ ⦃x y⦄, f x = f y → x = y :=
    fun x y g => (inv x).symm.trans ((congrArg s g).trans (inv y))
  exact Same.trans (B := D) ⟨(Iso.ofBijective f fi hf).symm⟩ ⟨Iso.ofBijective j hj jo⟩
end UniversalAlgebra.Search
