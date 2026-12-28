import UniversalAlgebra.Horn.Universal

/-! Universal clauses in mixed signatures. Empty lists on either side are allowed. -/
namespace UniversalAlgebra.Horn
universe s r u v
structure UniversalClause (L : Signature) where
  n : Nat
  premises : List (Atom L n)
  conclusions : List (Atom L n)

namespace UC
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L} {B : Obj.{s,r,v} L} {n : Nat}

def At (c : UniversalClause L) (A : Obj L) (ρ : Fin c.n → A) :=
  (∀ a ∈ c.premises, Sat A ρ a) → ∃ a ∈ c.conclusions, Sat A ρ a

def Holds (A : Obj L) (c : UniversalClause L) := ∀ ρ, At c A ρ
abbrev Theory (L : Signature) := UniversalClause L → Prop
def incidence (L : Signature.{s,r}) : Polarity (Obj.{s,r,u} L) (UniversalClause L) := ⟨Holds⟩
abbrev Models (T : Theory L) : ClassOf L := (incidence L).lower T
abbrev Laws (K : ClassOf L) := (incidence L).upper K

def positive (c : Clause L) : UniversalClause L := ⟨c.n,c.premises,[c.goal]⟩
def denial (d : Denial L) : UniversalClause L := ⟨d.n,d.premises,[]⟩
@[simp] theorem positive_iff (c : Clause L) : Holds A (positive c) ↔ Horn.Holds A c := by
  constructor
  · intro h ρ k
    obtain ⟨a,t,g⟩ := h ρ k
    exact List.mem_singleton.mp t ▸ g
  · exact fun h ρ k => ⟨c.goal,List.mem_singleton.mpr rfl,h ρ k⟩
@[simp] theorem denial_iff (d : Denial L) : Holds A (denial d) ↔ Avoid A d := by
  constructor
  · intro h ρ k
    obtain ⟨a,t,_⟩ := h ρ k
    cases t
  · exact fun h ρ k => False.elim (h ρ k)

/-- Implication and falsity form a complete Boolean basis. -/
inductive QF (L : Signature) (n : Nat) where
  | atom (a : Atom L n)
  | bot
  | imp (p q : QF L n)

def QF.eval (A : Obj L) (ρ : Fin n → A) : QF L n → Prop
  | .atom a => Sat A ρ a
  | .bot => False
  | .imp p q => p.eval A ρ → q.eval A ρ

theorem atom_iff (f : Hom A B) (e : f.Embeds) (ρ : Fin n → A) (a : Atom L n) :
    Sat B (f.toFun ∘ ρ) a ↔ Sat A ρ a := by
  refine ⟨?_,fun h => f.sat h⟩
  unfold Sat
  rw [← f.natural]
  exact f.embeds_iff.mp e _

theorem QF.embedding (p : QF L n) (f : Hom A B) (e : f.Embeds) (ρ : Fin n → A) :
    p.eval B (f.toFun ∘ ρ) ↔ p.eval A ρ := by
  induction p with
  | atom a => exact atom_iff f e ρ a
  | bot => rfl
  | imp p q i j => simp only [eval,i,j]

theorem sub (f : Hom A B) (e : f.Embeds) {c} (h : Holds B c) : Holds A c := by
  intro ρ k
  obtain ⟨a,t,g⟩ := h (f.toFun ∘ ρ) (fun a t => f.sat (k a t))
  exact ⟨a,t,(atom_iff f e ρ a).mp g⟩

variable {I : Type u} (U : Ultra I) (D : I → Obj.{s,r,u} L)

/-- Łoś for the matrix, at a tuple of representatives. -/
theorem los_at (c : UniversalClause L) (σ : Fin c.n → pi D) :
    At c (ultra U D) ((agreement U D).q.toFun ∘ σ) ↔
      U.mem (fun i => At c (D i) ((proj D i).toFun ∘ σ)) := by
  classical
  let P := fun a i => Sat (D i) ((proj D i).toFun ∘ σ) a
  constructor
  · intro h
    by_cases k : ∀ a ∈ c.premises, U.mem (P a)
    · obtain ⟨a,t,g⟩ := h fun a t => (los U D a σ).mpr (k a t)
      exact U.up ((los U D a σ).mp g) fun _ z _ => ⟨a,t,z⟩
    · apply Classical.byContradiction
      intro bad
      apply k
      intro a t
      exact (U.decideSet (P a)).resolve_right fun g =>
        bad (U.up g fun _ z p => False.elim (z (p a t)))
  · intro h k
    have m := U.allList c.premises P (fun a t => (los U D a σ).mp (k a t))
    obtain ⟨a,t,g⟩ := U.finiteCover c.conclusions P (U.both h m) (fun _ z => z.1 z.2)
    exact ⟨a,t,(los U D a σ).mpr g⟩

theorem ultra_holds {c} (h : U.mem (fun i => Holds (D i) c)) : Holds (ultra U D) c := by
  intro ρ
  obtain ⟨σ,rfl⟩ := liftTuple (agreement U D).q.toFun (agreement U D).onto ρ
  exact (los_at U D c σ).mpr (U.up h fun _ k => k _)

/-- The converse for closed sentences needs tuples in every factor.
This hypothesis is automatic at arity zero, even on empty carriers. -/
theorem los_holds (c : UniversalClause L) (base : ∀ i, Fin c.n → D i) :
    Holds (ultra U D) c ↔ U.mem (fun i => Holds (D i) c) := by
  classical
  refine ⟨?_,ultra_holds U D⟩
  intro h
  have ex (i : I) : ∃ ρ : Fin c.n → D i, At c (D i) ρ → Holds (D i) c := by
    by_cases k : Holds (D i) c
    · exact ⟨base i,fun _ => k⟩
    · unfold Holds at k
      obtain ⟨ρ,g⟩ := Classical.not_forall.mp k
      exact ⟨ρ,fun p => False.elim (g p)⟩
  obtain ⟨ρ,k⟩ := Classical.skolem.mp ex
  exact U.up ((los_at U D c (fun j i => ρ i j)).mp (h _)) k
end UC

def 𝕌 {L : Signature.{s,r}} (K : ClassOf.{s,r,u} L) := 𝕊 (ℙᵤ K)
end UniversalAlgebra.Horn
