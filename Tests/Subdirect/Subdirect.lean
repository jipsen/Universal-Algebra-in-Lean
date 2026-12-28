import UniversalAlgebra
open UniversalAlgebra UniversalAlgebra.Birkhoff UniversalAlgebra.CompleteOrder
namespace Tests.Subdirect
universe s u
variable {S : Nat → Type s} {T : Theory S} {A : Type u} (a : Model T A)
example (c : Congruence a) : Compact.{u,u} c ↔ ∃ L, Congruence.ofPairs a L = c :=
  Congruence.compact_iff c
example (c : InvCon a) : Compact.{u,u} c ↔ ∃ L, InvCon.ofPairs a L = c :=
  InvCon.compact_iff c
example (c : Congruence a) : SI c.quotientModel ↔ c.CMI := c.quotient_si_iff
example : (iSup (fun _ : Empty => (⊤ : InvCon a))).toCongruence = ⊥ := by
  rw [InvCon.forget_sup]
  exact antisymm (iSup_le fun i => nomatch i) (bot_le _)
example : (iInf (fun _ : Empty => (⊥ : InvCon a))).toCongruence = ⊤ := by
  rw [InvCon.forget_inf]
  exact antisymm (le_top _) (le_iInf fun i => nomatch i)
example (x y : A) (g : Hom a a) : (InvCon.principal a x y).r (g x) (g y) :=
  (InvCon.principal a x y).stable g (InvCon.principal_le.mp (refl _))
example (x y : A) (p : A → A) (hp : Congruence.Poly a p) :
    (Congruence.principal a x y).r (p x) (p y) :=
  hp.respects _ (Congruence.principal_le.mp (refl _))

def sig : Nat → Type := fun _ => Empty
def plain (X : Type) : Alg sig :=
  ⟨X,Free.raw ⟨fun {_} op _ => nomatch op⟩⟩
example : SI (plain Bool).model := by
  apply (si_iff_pair _).mpr
  refine ⟨false,true,by change (false : Bool) ≠ true; decide,?_⟩
  intro d h
  apply Classical.byContradiction
  intro bad
  apply h
  intro x y e
  apply Congruence.bot_iff.mpr
  change Bool at x y
  cases x <;> cases y
  · rfl
  · exact False.elim (bad e)
  · exact False.elim (bad (d.iseqv.symm e))
  · rfl
example (X : Type) (h : ∀ x y : X, x = y) : (plain X).SIIndex → False := by
  intro i
  obtain ⟨x,y,ne,_⟩ := (si_iff_pair _).mp ((plain X).factor_si i)
  obtain ⟨b,rfl⟩ := i.val.mkQ_surjective x
  obtain ⟨c,rfl⟩ := i.val.mkQ_surjective y
  exact ne (congrArg i.val.mkQ.toFun (h b c))
example : Algebra.Subdirect (plain Empty).diagonalSI := (plain Empty).subdirect_representation
example : Algebra.Subdirect (plain Unit).diagonalSI := (plain Unit).subdirect_representation
example (V : Variety sig) : 𝕊𝔻 (siPart V.members) = V.members := sd_variety V
end Tests.Subdirect
