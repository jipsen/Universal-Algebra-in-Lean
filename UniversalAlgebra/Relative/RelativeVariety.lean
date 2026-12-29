import UniversalAlgebra.Relative.RelativeJonsson

namespace UniversalAlgebra.Quasi
open CompleteOrder Birkhoff
universe u
variable {S : Nat → Type u} {T : Clause S → Prop} {A : Alg S} {K L : ClassOf S}

/-- A large set of factors suffices for each identity. -/
theorem large_id {I : Type u} {B : I → Alg S} (U : Ultra I)
    (h : U.mem (fun i => K (B i))) : Mod (Id K) (U.product B) := by
  let q := (U.agreement B).mkQ
  unfold Birkhoff.Mod
  refine @Models.mk S (Id K) _ (U.product B).model.ops ?_
  intro n l r law ρ
  obtain ⟨σ,rfl⟩ := liftTuple q (U.agreement B).mkQ_surjective ρ
  unfold Ultra.product
  dsimp only
  rw [← q.map_term,← q.map_term,(U.agreement B).mkQ_eq_mkQ]
  apply U.up h
  intro i k
  let f := Algebra.proj B i
  exact (f.map_term σ l).trans ((law _ k (f.toFun ∘ σ)).trans (f.map_term σ r).symm)

theorem rsi_union (cd : RelativelyCongruenceDistributive T) (k : ∀ B, K B → ModelsOf T B)
    (l : ∀ B, L B → ModelsOf T B) (r : RelativelySubdirectlyIrreducible T A)
    (h : 𝕍ᵣ T (fun B => K B ∨ L B) A) : 𝕍ᵣ T K A ∨ 𝕍ᵣ T L A := by
  obtain ⟨a,D,⟨_,⟨I,F,U,t,rfl⟩,j,i⟩,f,o⟩ :=
    relative_jonsson cd (fun B b => b.elim (k B) (l B)) h r
  have side (M : ClassOf S) (g : U.mem (fun z => M (F z))) : 𝕍ᵣ T M A :=
    relative_birkhoff.mpr ⟨a,h_models ⟨D,s_models ⟨_,large_id U g,j,i⟩,f,o⟩⟩
  rcases U.decideSet (fun z => K (F z)) with p|p
  · exact .inl (side K p)
  · exact .inr (side L (U.up p fun z n => (t z).resolve_left n))

structure RelVar (T : Clause S → Prop) where
  members : ClassOf S
  below : ∀ B, members B → ModelsOf T B
  closed : ∀ B, 𝕍ᵣ T members B → members B

namespace RelVar
instance : LE (RelVar T) := ⟨fun U V => ∀ B, U.members B → V.members B⟩
instance : CompleteOrder (RelVar T) where
  refl _ _ h := h
  trans h k B x := k B (h B x)
  antisymm := by
    rintro ⟨U,_,_⟩ ⟨V,_,_⟩ h k
    have e : U = V := funext fun B => propext ⟨h B,k B⟩
    subst V
    rfl
  infimum P := {
    members := fun B => ModelsOf T B ∧ ∀ U, P U → U.members B
    below := fun _ h => h.1
    closed := fun B h => ⟨h.1,fun U p => U.closed B ⟨h.1,
      monotone (fun _ k => k.2 U p) h.2⟩⟩ }
  lower h _ k := k.2 _ h
  greatest h B k := ⟨RelVar.below _ B k,fun U p => h U p B k⟩

def span (T : Clause S → Prop) (K : ClassOf S) : RelVar T where
  members := 𝕍ᵣ T K
  below _ h := h.1
  closed _ h := ⟨h.1,least (stable_hsp K) (fun _ t => t.2) h.2⟩

theorem join_iff (U V : RelVar T) : (U ⊔ V).members A ↔
    𝕍ᵣ T (fun B => U.members B ∨ V.members B) A := by
  let W := span T (fun B => U.members B ∨ V.members B)
  have k : U ⊔ V ≤ W := join_le.mpr
    ⟨fun B b => ⟨U.below B b,extensive (K := fun C => U.members C ∨ V.members C) (.inl b)⟩,
     fun B b => ⟨V.below B b,extensive (K := fun C => U.members C ∨ V.members C) (.inr b)⟩⟩
  obtain ⟨l,r⟩ := join_le.mp (refl (U ⊔ V))
  exact ⟨k A,fun h => (U ⊔ V).closed A ⟨h.1,
    monotone (fun B b => b.elim (l B) (r B)) h.2⟩⟩

theorem meet_iff (U V : RelVar T) :
    (U ⊓ V).members A ↔ U.members A ∧ V.members A := by
  obtain ⟨l,r⟩ := le_meet.mp (refl (U ⊓ V))
  refine ⟨fun h => ⟨l A h,r A h⟩,fun h => ⟨U.below A h.1,?_⟩⟩
  rintro _ (rfl|rfl)
  · exact h.1
  · exact h.2

theorem join_points (cd : RelativelyCongruenceDistributive T) (r : RelativelySubdirectlyIrreducible T A) (U V : RelVar T) :
    (U ⊔ V).members A ↔ U.members A ∨ V.members A := by
  obtain ⟨l,g⟩ := join_le.mp (refl (U ⊔ V))
  exact ⟨fun h => (rsi_union cd U.below V.below r ((join_iff U V).mp h)).imp
    (U.closed A) (V.closed A),fun h => h.elim (l A) (g A)⟩

theorem order_points (U V : RelVar T) :
    U ≤ V ↔ ∀ B, RelativelySubdirectlyIrreducible T B → U.members B → V.members B := by
  refine ⟨fun h B _ => h B,?_⟩
  intro h B b
  have sd : 𝕊𝔻 (points T) B := by rw [representation]; exact U.below B b
  obtain ⟨I,F,k,e,g⟩ := sd
  have t (i : I) : V.members (F i) := h _ (k i).2 (U.closed _
    ⟨(k i).1,⟨B,(sub_product_iff (K := U.members)).mpr
      (fun x y ne => ⟨B,b,Hom.id _,ne⟩),(Algebra.proj F i).comp e,g.onto i⟩⟩)
  exact V.closed _ ⟨U.below B b,⟨B,⟨_,⟨I,F,t,rfl⟩,e,g.injective⟩,Hom.id _,fun x => ⟨x,rfl⟩⟩⟩

theorem distributive (cd : RelativelyCongruenceDistributive T) (U V W : RelVar T) :
    U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W) := by
  apply antisymm <;> apply (order_points _ _).mpr <;> intro B r <;>
    simp only [meet_iff,join_points cd r,and_or_left] <;> exact fun h => h
end RelVar
end UniversalAlgebra.Quasi
