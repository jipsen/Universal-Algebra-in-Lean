import Equational.Horn.Deduction

namespace Equational.Horn
universe s r u
variable {L : Signature.{s,r}} {I : Type u} (U : Ultra I) (D : I → Obj.{s,r,u} L)

def empty (L : Signature) : Theory L := fun _ => False
def large (a : Fact L (pi D)) :=
  U.mem (fun i => (D i).trueAt (a.map (proj D i).toFun))

def agreement : Con (empty L) (pi D) where
  has := large U D
  base a h := U.up U.full fun i _ => (proj D i).push h
  sym := by
    intro x y h
    exact U.up h fun i e => Eq.symm e
  tr := by
    intro x y z h k
    exact U.up (U.both h k) fun i g => Eq.trans g.1 g.2
  op := by
    intro n f x y h
    apply U.up (U.allFin (fun j i => x j i = y j i) h)
    intro i e
    exact congrArg ((D i).act f) (funext e)
  subst := by
    intro n p x y h g
    apply U.up (U.both (U.allFin (fun j i => x j i = y j i) h) g)
    intro i e
    change (D i).rel p (fun j => y j i)
    rw [show (fun j => y j i) = (fun j => x j i) from (funext e.1).symm]
    exact e.2
  rule := fun _ t => False.elim t

def ultra := (agreement U D).quotient

theorem los {n} (a : Atom L n) (ρ : Fin n → pi D) :
    Sat (ultra U D) ((agreement U D).q.toFun ∘ ρ) a ↔
      U.mem (fun i => Sat (D i) ((proj D i).toFun ∘ ρ) a) := by
  unfold Sat ultra
  rw [← Hom.natural,Con.exact_q]
  unfold agreement large
  dsimp only
  simp only [Hom.natural]

theorem many {X : Type s} (l : List X) (p : X → I → Prop)
    (h : ∀ x ∈ l, U.mem (p x)) : U.mem (fun i => ∀ x ∈ l, p x i) := by
  induction l with
  | nil => exact U.up U.full fun _ _ _ g => by simp at g
  | cons x l ih =>
    apply U.up (U.both (h x (by simp)) (ih (fun y t => h y (by simp [t]))))
    intro i g y t
    rcases List.mem_cons.mp t with rfl|k
    · exact g.1
    · exact g.2 y k

theorem ultra_holds {c} (h : ∀ i, Holds (D i) c) : Holds (ultra U D) c := by
  intro ρ k
  let b := agreement U D
  obtain ⟨σ,rfl⟩ := liftTuple b.q.toFun b.onto ρ
  apply (los U D _ σ).mpr
  exact U.up (many U c.premises (fun a i => Sat (D i) ((proj D i).toFun ∘ σ) a)
    (fun a t => (los U D a σ).mp (k a t))) fun i g => h i _ g

theorem ultra_avoid {d} (h : ∀ i, Avoid (D i) d) : Avoid (ultra U D) d := by
  intro ρ k
  let b := agreement U D
  obtain ⟨σ,rfl⟩ := liftTuple b.q.toFun b.onto ρ
  obtain ⟨i,g⟩ := U.witness (many U d.premises
    (fun a i => Sat (D i) ((proj D i).toFun ∘ σ) a)
    (fun a t => (los U D a σ).mp (k a t)))
  exact h i _ g

abbrev ClassOf (L : Signature.{s,r}) := Obj.{s,r,u} L → Prop
def Laws (K : ClassOf L) (c : Clause L) := ∀ A, K A → Holds A c
def 𝕊 (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L :=
  fun A => ∃ B, K B ∧ ∃ f : Hom A B, f.Embeds
def ℙ (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L :=
  fun A => ∃ (J : Type u) (B : J → Obj.{s,r,u} L), (∀ i, K (B i)) ∧ A = pi B
def ℙᵤ (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L :=
  fun A => ∃ (J : Type u) (B : J → Obj.{s,r,u} L) (V : Ultra J), (∀ i, K (B i)) ∧ A = ultra V B
def ℚ (K : ClassOf L) := 𝕊 (ℙ (ℙᵤ K))
def Separates (K : ClassOf.{s,r,u} L) (A : Obj.{s,r,u} L) :=
  ∀ a : Fact L A, ¬ A.trueAt a → ∃ B, K B ∧ ∃ f : Hom A B, ¬ B.trueAt (a.map f.toFun)

theorem sp_iff {K : ClassOf.{s,r,max r u} L} {A : Obj.{s,r,max r u} L} :
    𝕊 (ℙ K) A ↔ Separates K A := by
  constructor
  · rintro ⟨_,⟨J,B,k,rfl⟩,f,g⟩ a n
    apply Classical.byContradiction
    intro h
    apply n
    apply f.embeds_iff.mp g
    apply (pi_fact B _).mpr
    intro i
    rw [Fact.map_map]
    exact Classical.byContradiction fun t => h ⟨_,k i,(proj B i).comp f,t⟩
  intro h
  let J := {a : Fact L A // ¬ A.trueAt a}
  obtain ⟨B,b⟩ := Classical.skolem.mp (fun i : J => h _ i.property)
  obtain ⟨f,k⟩ := Classical.skolem.mp (fun i => (b i).2)
  refine ⟨pi B,⟨J,B,fun i => (b i).1,rfl⟩,lift f,(Hom.embeds_iff _).mpr ?_⟩
  intro a t
  apply Classical.byContradiction
  intro n
  have e := (pi_fact B _).mp t ⟨a,n⟩
  rw [Fact.map_map] at e
  exact k ⟨a,n⟩ e

theorem preserve {K : ClassOf L} {A} (h : ℚ K A) : Models (Laws K) A := by
  rintro c l
  obtain ⟨_,⟨J,B,b,rfl⟩,f,g⟩ := h
  apply sub_holds f g
  apply pi_holds
  intro i
  obtain ⟨I,D,U,k,e⟩ := b i
  rw [e]
  exact ultra_holds U D fun j => l _ (k j)
end Equational.Horn
