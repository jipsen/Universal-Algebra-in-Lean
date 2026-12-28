import UniversalAlgebra.Subdirect.Irreducible
/-! Birkhoff's subdirect representation. The index is the type of all
completely meet-irreducible congruences, in the carrier universe.
Empty products are allowed, with SI factors required to be nontrivial. -/
namespace UniversalAlgebra
open CompleteOrder
universe s u v w
namespace Algebra
variable {S : Nat → Type s} {T : Theory S}
variable {I : Type v} {X : Algebra.{s,u} T} {Y : I → Algebra.{s,w} T}

/-- Embedding into a product with every coordinate onto. -/
structure Subdirect (e : Hom X (pi Y)) : Prop where
  injective : ∀ ⦃x y⦄, e x = e y → x = y
  onto : ∀ i (b : Y i), ∃ x, e x i = b

theorem SI_coordinate (h : SI X.model) (e : Hom X (pi Y)) (he : Subdirect e) :
    ∃ i, ∀ ⦃x y⦄, e x i = e y i → x = y := by
  obtain ⟨x,y,ne,k⟩ := (si_iff_pair _).mp h
  apply Classical.byContradiction
  intro bad
  apply ne
  apply he.injective
  funext i
  apply k ((proj Y i).comp e).ker
  intro l
  exact bad ⟨i,fun ⦃a b⦄ g => Congruence.bot_iff.mp (l (x := a) (y := b) g)⟩

variable (X : Algebra.{s,u} T)
/-- The canonical family, indexed by congruences and independent of choices. -/
abbrev SIIndex := {d : Congruence X.model // d.CMI}
def SIFactor (i : X.SIIndex) : Algebra.{s,u} T := ⟨_,i.val.quotientModel⟩
def diagonalSI : Hom X (pi X.SIFactor) :=
  lift (fun i => i.val.mkQ)
theorem factor_si (i : X.SIIndex) : SI (X.SIFactor i).model :=
  i.val.quotient_si i.property

theorem subdirect_representation : Subdirect X.diagonalSI := by
  constructor
  · intro x y h
    apply (Congruence.bot_iff (a := X.model)).mp
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,_,k,g⟩ := (⊥ : Congruence X.model).separate ne
    exact g (d.mkQ_eq_mkQ.mp (congrFun h ⟨d,k⟩))
  · exact fun i => i.val.mkQ_surjective

/-- SI in the congruence sense agrees with the product definition. -/
theorem si_iff_coordinate : SI X.model ↔
    ∀ {J : Type u} (Z : J → Algebra.{s,u} T) (e : Hom X (pi Z)), Subdirect e →
      ∃ i, ∀ ⦃x y⦄, e x i = e y i → x = y := by
  constructor
  · exact fun h _ _ e he => SI_coordinate h e he
  · intro h
    obtain ⟨i,k⟩ := h _ _ X.subdirect_representation
    have g : i.val ≤ ⊥ := fun ⦃x y⦄ e =>
      Congruence.bot_iff.mpr (k (x := x) (y := y) (i.val.mkQ_eq_mkQ.mpr e))
    unfold SI
    rw [← antisymm g (bot_le _)]
    exact i.property
end Algebra

namespace Birkhoff
variable {S : Nat → Type u}
def 𝕊𝔻 (K : ClassOf S) : ClassOf S :=
  fun A => ∃ (I : Type u) (B : I → Alg S), (∀ i, K (B i)) ∧
    ∃ e : Algebra.Hom A (Algebra.pi B), Algebra.Subdirect e
def siPart (K : ClassOf S) : ClassOf S := fun A => K A ∧ SI A.model

theorem sd_sub_product {K : ClassOf S} {A} (h : 𝕊𝔻 K A) : 𝕊 (ℙ K) A := by
  obtain ⟨I,B,k,e,g⟩ := h
  exact ⟨_,⟨I,B,k,rfl⟩,e,g.injective⟩

theorem sd_variety (V : Variety S) : 𝕊𝔻 (siPart V.members) = V.members := by
  funext A
  apply propext
  constructor
  · intro h
    obtain ⟨B,⟨I,F,k,rfl⟩,e,g⟩ := sd_sub_product h
    exact V.stable.2.1 _ ⟨_, V.stable.2.2 _ ⟨I,F,fun i => (k i).1,rfl⟩,e,g⟩
  · intro h
    refine ⟨_,A.SIFactor,?_,A.diagonalSI,A.subdirect_representation⟩
    intro i
    exact ⟨V.stable.1 _ ⟨A,h,i.val.mkQ,i.val.mkQ_surjective⟩,A.factor_si i⟩

theorem generated_by_si (V : Variety S) : 𝕍 (siPart V.members) = V.members := by
  funext A
  apply propext
  constructor
  · exact least V.stable (fun _ h => h.1)
  · intro h
    have k : 𝕊𝔻 (siPart V.members) A := by rw [sd_variety]; exact h
    exact ⟨A,sd_sub_product k,Hom.id _,fun x => ⟨x,rfl⟩⟩

theorem identities_si (V : Variety S) : Id (siPart V.members) = Id V.members :=
  (same_identities _).symm.trans (congrArg Id (generated_by_si V))
end Birkhoff
end UniversalAlgebra
