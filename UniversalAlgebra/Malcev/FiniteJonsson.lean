import UniversalAlgebra.Malcev.JonssonLemma

namespace UniversalAlgebra.Birkhoff
universe u
variable {S : Nat → Type u} {I : Type u} {B : I → Alg S}

def FiniteGenerators (K : ClassOf S) :=
  (∃ L : List (Alg S), ∀ A, K A → A ∈ L) ∧
  ∀ A, K A → ∃ L : List A.carrier, ∀ x, x ∈ L

private theorem op_heq {D E : Alg S} (e : D = E) {n} (op : S n)
    {x : Fin n → D} {y : Fin n → E} (h : ∀ i, HEq (x i) (y i)) :
    HEq (@Ops.act S _ D.model.ops n op x) (@Ops.act S _ E.model.ops n op y) := by
  subst E
  rw [show x = y from funext fun i => eq_of_heq (h i)]

/-- A finite family of finite algebras has every ultraproduct embeddable
in one of its members. This weaker-than-isomorphism formulation also
handles a product made empty by a single empty factor. -/
theorem finite_ultra {K : ClassOf S} (fin : FiniteGenerators K) (U : Ultra I)
    (k : ∀ i, K (B i)) : 𝕊 K (U.product B) := by
  classical
  obtain ⟨L,hl⟩ := fin.1
  obtain ⟨D,_,big⟩ := U.finiteCover L (fun D i => B i = D) U.full
    (fun i _ => ⟨_,hl _ (k i),rfl⟩)
  obtain ⟨i,hi⟩ := U.witness big
  have kd : K D := hi ▸ k i
  obtain ⟨M,hm⟩ := fin.2 D kd
  have cover : ∀ x : (∀ i, B i), ∃ y : D, U.mem (fun i => HEq (x i) y) := by
    intro x
    have c : ∀ i, B i = D → ∃ y ∈ M, HEq (x i) y := by
      intro j e
      let y : D := cast (congrArg Algebra.carrier e) (x j)
      exact ⟨y,hm y,(cast_heq _ _).symm⟩
    obtain ⟨y,_,hy⟩ := U.finiteCover M (fun y i => HEq (x i) y) big c
    exact ⟨y,hy⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp cover
  let g : Algebra.Hom (Algebra.pi B) D := {
    toFun := f
    map_op := by
      intro n op x
      let z := @Ops.act S _ (Algebra.pi B).model.ops n op x
      have all := U.allFin (fun t j => HEq (x t j) (f (x t))) (fun t => hf (x t))
      obtain ⟨j,e,r,s⟩ := U.witness (U.both big (U.both (hf z) all))
      exact eq_of_heq (r.symm.trans (op_heq e op (x := fun t => x t j) (y := f ∘ x) s)) }
  have respects : ∀ ⦃x y⦄, (U.agreement B).r x y → g x = g y := by
    intro x y e
    obtain ⟨j,r,s,t⟩ := U.witness (U.both (hf x) (U.both (hf y) e))
    exact eq_of_heq (r.symm.trans ((heq_of_eq t).trans s))
  refine ⟨D,kd,(U.agreement B).lift g respects,?_⟩
  intro x y e
  obtain ⟨p,rfl⟩ := (U.agreement B).mkQ_surjective x
  obtain ⟨q,rfl⟩ := (U.agreement B).mkQ_surjective y
  change f p = f q at e
  apply (U.agreement B).mkQ_eq_mkQ.mpr
  exact U.up (U.both (hf p) (hf q)) fun _ h =>
    eq_of_heq (h.1.trans ((heq_of_eq e).trans h.2.symm))

theorem finite_jonsson {K : ClassOf S} (fin : FiniteGenerators K) (cd : ClassCD (𝕍 K)) :
    ∀ A, siPart (𝕍 K) A → ℍ (𝕊 K) A := by
  intro A h
  obtain ⟨C,⟨E,⟨I,F,U,k,rfl⟩,j,hj⟩,f,hf⟩ := jonsson_lemma cd A h
  obtain ⟨D,kd,g,hg⟩ := finite_ultra fin U k
  exact ⟨C,⟨D,kd,g.comp j,fun _ _ e => hj (hg e)⟩,f,hf⟩

theorem jonsson_of_terms {K : ClassOf S} (terms : Conditions.Jonsson (Id K)) :
    ∀ A, siPart (𝕍 K) A → ℍ (𝕊 (ℙᵤ K)) A := by
  apply jonsson_lemma
  rw [hsp,class_cd_iff,Conditions.jonsson_iff]
  exact terms

end UniversalAlgebra.Birkhoff

namespace UniversalAlgebra.Birkhoff
universe u
variable {S : Nat → Type u} {K : ClassOf S}

theorem ultra_in_variety {D} (h : ℙᵤ K D) : 𝕍 K D := by
  obtain ⟨I,B,U,k,rfl⟩ := h
  let q := U.agreement B
  exact ⟨_,⟨_,⟨I,B,k,rfl⟩,Hom.id _,fun _ _ e => e⟩,q.mkQ,q.mkQ_surjective⟩

theorem si_hsu (cd : ClassCD (𝕍 K)) :
    siPart (𝕍 K) = siPart (ℍ (𝕊 (ℙᵤ K))) := by
  funext D
  apply propext
  constructor
  · exact fun h => ⟨jonsson_lemma cd D h,h.2⟩
  · rintro ⟨⟨C,⟨E,u,j,hj⟩,g,hg⟩,h⟩
    have v := stable_hsp K
    exact ⟨v.1 _ ⟨C,v.2.1 _ ⟨E,ultra_in_variety u,j,hj⟩,g,hg⟩,h⟩

theorem si_hs (fin : FiniteGenerators K) (cd : ClassCD (𝕍 K)) :
    siPart (𝕍 K) = siPart (ℍ (𝕊 K)) := by
  funext D
  apply propext
  constructor
  · exact fun h => ⟨finite_jonsson fin cd D h,h.2⟩
  · rintro ⟨⟨C,⟨E,u,j,hj⟩,g,hg⟩,h⟩
    have v := stable_hsp K
    exact ⟨v.1 _ ⟨C,v.2.1 _ ⟨E,extensive u,j,hj⟩,g,hg⟩,h⟩
end UniversalAlgebra.Birkhoff
