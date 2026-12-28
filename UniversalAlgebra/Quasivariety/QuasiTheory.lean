import UniversalAlgebra.Relative.RelCon

namespace UniversalAlgebra.Quasi
open Birkhoff CompleteOrder
universe u v
variable {S : Nat → Type u} {T : Clause S → Prop}

def consequence (T : Clause S → Prop) := Laws (ModelsOf T)
theorem incl (c) (h : T c) : consequence T c := fun _ k => k c h
theorem closed_models (T : Clause S → Prop) :
    ModelsOf (consequence T) = ModelsOf T := by
  funext A
  exact propext ⟨fun h c t => h c (incl c t),fun h _ l => l _ h⟩

abbrev syntaxAlg (S : Nat → Type u) (n : Nat) : Alg S :=
  ⟨TermOn S (Fin n),Free.raw TermOn.ops⟩
abbrev inst {n} (t : Term S n) := t.instantiate TermOn.var
def hyp (c : Clause S) (p q : TermOn S (Fin c.n)) :=
  ∃ e ∈ c.premises, inst e.1 = p ∧ inst e.2 = q

def Derivable (T : Clause S → Prop) (c : Clause S) :=
  Proof T (syntaxAlg S c.n) (hyp c) (inst c.goal.1) (inst c.goal.2)

theorem completeness (c : Clause S) : Derivable T c ↔ consequence T c := by
  let A := syntaxAlg S c.n
  constructor
  · intro h B b ρ k
    let f : Algebra.Hom A B :=
      ⟨@TermOn.eval S _ B B.model.ops ρ,fun {_} _ _ => rfl⟩
    have ev (t : Term S c.n) : f (inst t) = valAt B ρ t :=
      f.map_term TermOn.var t
    have l : Rel.gen T A (hyp c) ≤ Rel.kernel f b := by
      apply Rel.gen_le.mpr
      rintro _ _ ⟨e,g,rfl,rfl⟩
      change f (inst e.1) = f (inst e.2)
      rw [ev,ev]
      exact k e g
    have z : f (inst c.goal.1) = f (inst c.goal.2) := l h
    rw [ev,ev] at z
    exact z
  · intro h
    let d := Rel.gen T A (hyp c)
    let q := d.con.mkQ
    have eq (e : Eqn S c.n) : Sat (factor A d.con) (q.toFun ∘ TermOn.var) e ↔
        Proof T A (hyp c) (inst e.1) (inst e.2) := by
      unfold Sat
      rw [← q.map_term,← q.map_term,d.con.mkQ_eq_mkQ]
      rfl
    exact (eq _).mp (h _ d.model _ fun e he =>
      (eq _).mpr (Proof.given ⟨e,he,rfl,rfl⟩))

/-- Subquasivarieties of the models of T, including the empty-meet bound. -/
structure SubQ (T : Clause S → Prop) where
  members : ClassOf S
  below : ∀ A, members A → ModelsOf T A
  closed : ∀ A, ModelsOf (Laws members) A → members A

structure Extension (T : Clause S → Prop) where
  laws : Clause S → Prop
  above : ∀ c, T c → laws c
  closed : ∀ c, consequence laws c → laws c

namespace SubQ
instance : LE (SubQ T) := ⟨fun U V => ∀ A, U.members A → V.members A⟩
instance : CompleteOrder (SubQ T) where
  refl _ _ h := h
  trans h k A x := k A (h A x)
  antisymm := by
    rintro ⟨U,_,_⟩ ⟨V,_,_⟩ h k
    have e : U = V := funext fun A => propext ⟨h A,k A⟩
    subst V
    rfl
  infimum P := {
    members := fun A => ModelsOf T A ∧ ∀ U, P U → U.members A
    below := fun _ h => h.1
    closed := fun A h => ⟨fun c t => h c fun _ k => k.1 c t,
      fun U p => U.closed A fun c l => h c fun B k => l B (k.2 U p)⟩ }
  lower h _ k := k.2 _ h
  greatest h A k := ⟨SubQ.below _ A k,fun U p => h U p A k⟩

def span (K : ClassOf S) (k : ∀ A, K A → ModelsOf T A) : SubQ T where
  members := ModelsOf (Laws K)
  below _ h c t := h c fun A a => k A a c t
  closed _ h c l := h c fun _ a => a c l

theorem span_le {K : ClassOf S} {k : ∀ A, K A → ModelsOf T A} {U : SubQ T} :
    span K k ≤ U ↔ ∀ A, K A → U.members A :=
  ⟨fun h A a => h A fun _ l => l A a,
   fun h A a => U.closed A fun c l => a c fun B b => l B (h B b)⟩

theorem sup_eq {I : Type v} (f : I → SubQ T) :
    iSup f = span (fun A => ∃ i, (f i).members A)
      (fun A ⟨i,h⟩ => (f i).below A h) := by
  apply antisymm
  · exact iSup_le fun i A k _ l => l A ⟨i,k⟩
  · exact span_le.mpr fun A ⟨i,h⟩ => le_iSup f i A h

def theory (U : SubQ T) : Extension T where
  laws := Laws U.members
  above c t A a := U.below A a c t
  closed _ h A a := h A fun _ l => l A a
end SubQ

namespace Extension
instance : LE (Extension T) := ⟨fun U V => ∀ c, U.laws c → V.laws c⟩
instance : CompleteOrder (Extension T) where
  refl _ _ h := h
  trans h k c x := k c (h c x)
  antisymm := by
    rintro ⟨U,_,_⟩ ⟨V,_,_⟩ h k
    have e : U = V := funext fun c => propext ⟨h c,k c⟩
    subst V
    rfl
  infimum P := {
    laws := fun c => ∀ U, P U → U.laws c
    above := fun c t U _ => U.above c t
    closed := fun c h U p => U.closed c fun A a => h A fun e k => a e (k U p) }
  lower h _ k := k _ h
  greatest h c k U p := h U p c k

def models (U : Extension T) : SubQ T where
  members := ModelsOf U.laws
  below _ h c t := h c (U.above c t)
  closed _ h c t := h c (incl _ t)
end Extension

def dual (T : Clause S → Prop) : OrderDuality (SubQ T) (Extension T) where
  toFun := SubQ.theory
  invFun := Extension.models
  left U := antisymm U.closed fun A a _ l => l A a
  right U := antisymm U.closed incl
  order := by
    intro U V
    exact ⟨fun k _ l A h => l A (k A h),fun k A h =>
      V.closed A fun c l => k c l A h⟩

end UniversalAlgebra.Quasi
