import UniversalAlgebra.Subdirect.Basic

namespace UniversalAlgebra
open CompleteOrder
universe u v
structure IndexFilter (I : Type u) where
  mem : (I → Prop) → Prop
  full : mem (fun _ => True)
  up : ∀ {p q}, mem p → (∀ i, p i → q i) → mem q
  both : ∀ {p q}, mem p → mem q → mem (fun i => p i ∧ q i)

structure Ultra (I : Type u) extends IndexFilter I where
  proper : ¬ mem (fun _ => False)
  decideSet : ∀ p, mem p ∨ mem (fun i => ¬ p i)

variable {I : Type u}
namespace IndexFilter
instance : LE (IndexFilter I) := ⟨fun f g => ∀ p, f.mem p → g.mem p⟩
instance : CompleteOrder (IndexFilter I) where
  refl _ _ h := h
  trans h k p e := k p (h p e)
  antisymm := by
    rintro ⟨p,_,_,_⟩ ⟨q,_,_,_⟩ h k
    have e : p = q := funext fun i => propext ⟨h i,k i⟩
    subst q; rfl
  infimum P := {
    mem p := ∀ f, P f → f.mem p
    full := fun f _ => f.full
    up := fun h k f e => f.up (h f e) k
    both := fun h k f e => f.both (h f e) (k f e) }
  lower h _ k := k _ h
  greatest h p k f e := h f e p k

def adjoin (f : IndexFilter I) (p : I → Prop) : IndexFilter I where
  mem q := f.mem (fun i => p i → q i)
  full := f.up f.full fun _ _ _ => trivial
  up h k := f.up h fun i g t => k i (g t)
  both h k := f.up (f.both h k) fun _ g t => ⟨g.1 t,g.2 t⟩

theorem extend (f : IndexFilter I) (hf : ¬ f.mem (fun _ => False)) :
    ∃ U : Ultra I, f ≤ U.toIndexFilter := by
  classical
  let Q := fun g : IndexFilter I => (g ≤ f ∨ f ≤ g) ∧ ¬ g.mem (fun _ => False)
  have closed : ∀ P, Chain P → (∀ x, P x → Q x) → Q (supOf P) := by
    intro P c h
    by_cases e : ∃ x, P x
    · obtain ⟨x,hx⟩ := e
      let g : IndexFilter I := {
        mem p := ∃ y, P y ∧ y.mem p
        full := ⟨x,hx,x.full⟩
        up := by
          rintro p q ⟨y,hy,k⟩ l
          exact ⟨y,hy,y.up k l⟩
        both := by
          rintro p q ⟨y,hy,k⟩ ⟨z,hz,l⟩
          rcases c y hy z hz with a|a
          · exact ⟨z,hz,z.both (a _ k) l⟩
          · exact ⟨y,hy,y.both k (a _ l)⟩ }
      have b : supOf P ≤ g := iSup_le fun i p k => ⟨_,i.property,k⟩
      constructor
      · by_cases l : f ≤ supOf P
        · exact .inr l
        · exact .inl (iSup_le fun i => (h _ i.property).1.resolve_right
            fun k => l (CompleteOrder.trans k (below_supOf i.property)))
      · intro k
        obtain ⟨y,hy,l⟩ := b _ k
        exact (h y hy).2 l
    · have b : supOf P ≤ f := iSup_le fun i => False.elim (e ⟨_,i.property⟩)
      exact ⟨.inl b,fun k => hf (b _ k)⟩
  obtain ⟨g,hg,k⟩ := maximal Q closed
  have fg := hg.1.elim (fun e => k f ⟨.inl (refl _),hf⟩ e) id
  refine ⟨⟨g,hg.2,?_⟩,fg⟩
  intro p
  by_cases hp : g.mem (fun i => ¬ p i)
  · exact .inr hp
  · have le : g ≤ g.adjoin p := fun q e => g.up e (fun _ h _ => h)
    have m := k (g.adjoin p) ⟨.inr (CompleteOrder.trans fg le),hp⟩ le
    exact .inl (m p (g.up g.full (fun _ _ h => h)))
end IndexFilter

namespace Ultra
variable (U : Ultra I)
theorem witness {p} (h : U.mem p) : ∃ i, p i := by
  exact Classical.byContradiction fun k => U.proper (U.up h fun i g => k ⟨i,g⟩)

theorem allFin {n} (p : Fin n → I → Prop) (h : ∀ j, U.mem (p j)) :
    U.mem (fun i => ∀ j, p j i) := by
  induction n with
  | zero => exact U.up U.full fun _ _ j => nomatch j
  | succ n ih =>
    have k := ih (fun j => p j.succ) (fun j => h j.succ)
    apply U.up (U.both (h 0) k)
    intro i e j
    cases j using Fin.cases with
    | zero => exact e.1
    | succ j => exact e.2 j

theorem allList {X : Type v} (l : List X) (p : X → I → Prop)
    (h : ∀ x ∈ l, U.mem (p x)) : U.mem (fun i => ∀ x ∈ l, p x i) := by
  induction l with
  | nil => exact U.up U.full fun _ _ _ g => by simp at g
  | cons x l ih =>
    apply U.up (U.both (h x (by simp)) (ih (fun y t => h y (by simp [t]))))
    intro i g y t
    rcases List.mem_cons.mp t with rfl|k
    · exact g.1
    · exact g.2 y k

theorem finiteCover {X : Type v} (L : List X) (p : X → I → Prop) {q}
    (hq : U.mem q) (h : ∀ i, q i → ∃ x ∈ L, p x i) : ∃ x ∈ L, U.mem (p x) := by
  induction L generalizing q with
  | nil =>
    obtain ⟨i,e⟩ := U.witness hq
    obtain ⟨x,k,_⟩ := h i e
    cases k
  | cons x L ih =>
    rcases U.decideSet (p x) with e|e
    · exact ⟨x,by simp,e⟩
    · have k : ∀ i, q i ∧ ¬ p x i → ∃ y ∈ L, p y i := by
        intro i g
        obtain ⟨y,m,r⟩ := h i g.1
        rcases List.mem_cons.mp m with rfl|m
        · exact False.elim (g.2 r)
        · exact ⟨y,m,r⟩
      obtain ⟨y,m,r⟩ := ih (U.both hq e) k
      exact ⟨y,List.mem_cons_of_mem _ m,r⟩

variable {S : Nat → Type u} {T : Theory S} (B : I → Algebra.{u,u} T)
def agreement : Congruence (Algebra.pi B).model where
  r x y := U.mem (fun i => x i = y i)
  iseqv := ⟨fun x => U.up U.full fun _ _ => rfl,fun h => U.up h fun _ e => e.symm,
    fun h k => U.up (U.both h k) fun _ e => e.1.trans e.2⟩
  compatible op x y e := by
    apply U.up (U.allFin (fun j i => x j i = y j i) e)
    intro i k
    exact congrArg (@Ops.act S _ (B i).model.ops _ op) (funext k)

def product : Algebra.{u,u} T := ⟨_,(U.agreement B).quotientModel⟩
end Ultra

namespace Birkhoff
variable {S : Nat → Type u}
def ℙᵤ (K : ClassOf S) : ClassOf S := fun A =>
  ∃ (I : Type u) (B : I → Alg S) (U : Ultra I), (∀ i, K (B i)) ∧ A = U.product B
end Birkhoff
end UniversalAlgebra
