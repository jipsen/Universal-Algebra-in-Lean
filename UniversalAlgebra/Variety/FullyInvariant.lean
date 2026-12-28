import UniversalAlgebra.Variety.InvariantCongruence

/-! Fully invariant congruences of the absolutely free term algebra on ℕ.
The inverse theory tests every tuple, including the unique empty tuple. -/
namespace UniversalAlgebra
universe u v
abbrev omegaTerms (S : Nat → Type u) :=
  Free.raw (inferInstance : Ops S (TermOn S Nat))

abbrev FCon (S : Nat → Type u) := InvCon (omegaTerms S)

open CompleteOrder
variable {S : Nat → Type u} {ι : Type v}
namespace FCon
theorem endomorphism_iff (θ : Congruence (omegaTerms S)) :
    (∀ (σ : Nat → TermOn S Nat) {p q}, θ.r p q → θ.r (p.subst σ) (q.subst σ)) ↔
    (∀ (f : Hom (omegaTerms S) (omegaTerms S)) {p q}, θ.r p q → θ.r (f p) (f q)) := by
  constructor
  · intro h f p q e
    have ev (t : TermOn S Nat) : f t = t.subst (f.toFun ∘ TermOn.var) := by
      have k := TermOn.map_eval f.toFun f.map_op TermOn.var t
      change f (t.subst TermOn.var) = _ at k
      rw [TermOn.subst_id] at k
      exact k
    rw [ev p, ev q]
    exact h _ e
  · intro h σ p q e
    exact h ⟨TermOn.eval σ,TermOn.eval_preserves σ⟩ e

/-- Substitution invariance is just endomorphism invariance on the term algebra. -/
theorem invariant (θ : FCon S) (σ : Nat → TermOn S Nat) {p q}
    (h : θ.r p q) : θ.r (p.subst σ) (q.subst σ) :=
  (endomorphism_iff θ.toCongruence).mpr θ.stable σ h

abbrev generate (R : TermOn S Nat → TermOn S Nat → Prop) : FCon S :=
  InvCon.generated (omegaTerms S) R

theorem generate_le {R : TermOn S Nat → TermOn S Nat → Prop} {θ : FCon S} :
    generate R ≤ θ ↔ ∀ ⦃p q⦄, R p q → θ.r p q := InvCon.generated_le

theorem sup_eq (f : ι → FCon S) :
    iSup f = generate (fun p q => ∃ i, (f i).r p q) := by
  apply antisymm
  · exact iSup_le fun i _ _ h _ k => k ⟨i,h⟩
  · apply generate_le.mpr
    rintro p q ⟨i,h⟩
    exact le_iSup f i h

def identities (θ : FCon S) : Theory S :=
  fun n l r => ∀ σ : Fin n → TermOn S Nat, θ.r (l.instantiate σ) (r.instantiate σ)

theorem respects (θ : FCon S) {p q : TermOn S Nat}
    (d : Derives θ.identities p q) : θ.r p q := by
  induction d with
  | axiom_ e σ => exact e σ
  | refl => exact θ.iseqv.refl _
  | symm _ ih => exact θ.iseqv.symm ih
  | trans _ _ h k => exact θ.iseqv.trans h k
  | congr f _ ih => exact θ.compatible f _ _ ih

def theory (θ : FCon S) : EqTheory S where
  laws := θ.identities
  closed := by
    funext n l r
    exact propext ⟨fun h σ => θ.respects (Theory.instantiate h σ),
      fun e => Theory.extensive θ.identities e⟩

/-- Extend an arbitrary finite tuple to a substitution on ℕ. The fallback
value can be the instantiated left side, even in the zero-variable case. -/
def extend {X : Type v} {n : Nat} (σ : Fin n → TermOn S X) (t : TermOn S X)
    (i : Nat) : TermOn S X := if h : i < n then σ ⟨i,h⟩ else t

theorem extend_eq {X : Type v} {n : Nat} (σ : Fin n → TermOn S X) (t : TermOn S X) :
    TermOn.subst (extend σ t) ∘ (TermOn.var ∘ Fin.val) = σ := by
  funext i
  change extend σ t i.val = σ i
  simp [extend,i.isLt]

theorem recover (θ : FCon S) {p q : TermOn S Nat} (h : θ.r p q) :
    Derives θ.identities p q := by
  obtain ⟨m,e,d,hp,hq⟩ := TermOn.finiteContext p q
  have law : θ.identities m (p.encode e) (q.encode e) := by
    intro σ
    let τ := σ ∘ e
    have ev (t : TermOn S Nat) : t.subst τ = (t.encode e).instantiate σ := by
      induction t with
      | var => rfl
      | app f ts ih => exact congrArg (TermOn.app f) (funext ih)
    have k := FCon.invariant θ τ h
    rwa [ev,ev] at k
  have k := Derives.axiom_ law (TermOn.var ∘ d)
  rwa [hp,hq] at k
end FCon

def EqTheory.fcon (T : EqTheory S) : FCon S where
  toCongruence := Free.congruence T.laws Nat
  stable := (FCon.endomorphism_iff (Free.congruence T.laws Nat)).mp
    (fun σ _ _ e => Derives.subst e σ)

@[simp] theorem FCon.roundtrip (θ : FCon S) : θ.theory.fcon = θ :=
  InvCon.ext fun _ _ => ⟨θ.respects, θ.recover⟩

@[simp] theorem EqTheory.fcon_roundtrip (T : EqTheory S) : T.fcon.theory = T := by
  apply antisymm
  · intro n l r e
    rw [← T.closed]
    have d : Derives T.laws (l.instantiate (TermOn.var ∘ Fin.val))
        (r.instantiate (TermOn.var ∘ Fin.val)) := e _
    let t := l.instantiate TermOn.var
    have k := d.subst (FCon.extend (TermOn.var : Fin n → TermOn S (Fin n)) t)
    rw [TermOn.subst_instantiate,TermOn.subst_instantiate,FCon.extend_eq] at k
    exact k
  · exact fun _ _ _ e σ => Derives.axiom_ e σ

theorem EqTheory.order_iff {T U : EqTheory S} : T ≤ U ↔ T.fcon ≤ U.fcon := by
  constructor
  · exact fun h _ _ d => Derives.mono d h
  · intro h
    have k : T.fcon.theory ≤ U.fcon.theory := fun _ _ _ e σ => h (e σ)
    simpa only [EqTheory.fcon_roundtrip] using k

def Variety.fcon (V : Variety S) := V.theory.fcon
def FCon.variety (θ : FCon S) := θ.theory.variety

@[simp] theorem Variety.fcon_roundtrip (V : Variety S) : V.fcon.variety = V := by
  simp [Variety.fcon,FCon.variety]
@[simp] theorem FCon.variety_roundtrip (θ : FCon S) : θ.variety.fcon = θ := by
  simp [Variety.fcon,FCon.variety]

theorem Variety.fcon_dual {V W : Variety S} : V ≤ W ↔ W.fcon ≤ V.fcon :=
  Variety.dual.trans EqTheory.order_iff
end UniversalAlgebra
