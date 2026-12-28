import UniversalAlgebra.Horn.Quotient
import UniversalAlgebra.Relative.RelCon

/-! Equality-only Horn syntax and relative congruences agree with the
quasi-equational API. The translations preserve all premise lists, including
empty lists, and do not require a nonempty carrier. -/
namespace UniversalAlgebra.Quasi
open Birkhoff
universe u
variable {S : Nat → Type u}

def Eqn.toAtom {n} (e : Eqn S n) : Horn.Atom (Horn.algebraic S) n :=
  .eq e.1 e.2

def fromAtom {n} : Horn.Atom (Horn.algebraic S) n → Eqn S n
  | .eq x y => (x,y)
  | .rel p _ => nomatch p

@[simp] theorem from_toAtom {n} (e : Eqn S n) : fromAtom e.toAtom = e := by
  cases e; rfl

@[simp] theorem to_fromAtom {n} (a : Horn.Atom (Horn.algebraic S) n) :
    (fromAtom a).toAtom = a := by
  cases a with
  | eq => rfl
  | rel p _ => cases p

def toHorn (c : Clause S) : Horn.Clause (Horn.algebraic S) :=
  ⟨c.n,c.premises.map Eqn.toAtom,c.goal.toAtom⟩

def fromHorn (c : Horn.Clause (Horn.algebraic S)) : Clause S :=
  ⟨c.n,c.premises.map fromAtom,fromAtom c.goal⟩

@[simp] theorem from_toHorn (c : Clause S) : fromHorn (toHorn c) = c := by
  cases c
  simp [fromHorn,toHorn,List.map_map,Function.comp_def]

@[simp] theorem to_fromHorn (c : Horn.Clause (Horn.algebraic S)) :
    toHorn (fromHorn c) = c := by
  cases c
  simp [fromHorn,toHorn,List.map_map,Function.comp_def]

def toTheory (T : Clause S → Prop) : Horn.Theory (Horn.algebraic S) :=
  fun c => T (fromHorn c)

theorem holds_toHorn (A : Alg S) (c : Clause S) :
    Horn.Holds (Horn.ofAlgebra A) (toHorn c) ↔ Holds A c := by
  constructor
  · intro h ρ p
    apply h ρ
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact p e he
  · intro h ρ p
    apply h ρ
    intro e he
    exact p e.toAtom (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem models_toHorn (A : Alg S) (T : Clause S → Prop) :
    Horn.Models (toTheory T) (Horn.ofAlgebra A) ↔ ModelsOf T A := by
  constructor
  · intro h c hc
    exact (holds_toHorn A c).mp (h (toHorn c) (by simpa [toTheory] using hc))
  · intro h c hc
    rw [← to_fromHorn c]
    exact (holds_toHorn A _).mpr (h _ hc)

variable {T : Clause S → Prop} {A : Alg S}

def Rel.toHorn (d : Rel T A) : Horn.Con (toTheory T) (Horn.ofAlgebra A) where
  has
    | .eq x y => d.con.r x y
    | .rel p _ => nomatch p
  base := by
    rintro (⟨x,y⟩|⟨p,t⟩)
    · intro h
      change x = y at h
      subst y
      exact d.con.iseqv.refl x
    · cases p
  sym := d.con.iseqv.symm
  tr := d.con.iseqv.trans
  op := d.con.compatible
  subst := fun p => nomatch p
  rule := by
    intro c hc ρ h
    have e := d.rule (fromHorn c) hc ρ
    have ep : ∀ a ∈ (fromHorn c).premises,
        d.con.r (valAt A ρ a.1) (valAt A ρ a.2) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have z := h b hb
      cases b with
      | eq => exact z
      | rel p _ => cases p
    have z := e ep
    cases c with
    | mk n ps g =>
      cases g with
      | eq => exact z
      | rel p _ => cases p

def Rel.fromHorn (d : Horn.Con (toTheory T) (Horn.ofAlgebra A)) : Rel T A where
  con := d.eqPart
  rule := by
    intro c hc ρ h
    apply d.rule (Quasi.toHorn c) (by simpa [toTheory] using hc) ρ
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact h e he

@[simp] theorem Rel.from_toHorn (d : Rel T A) : Rel.fromHorn d.toHorn = d := by
  cases d
  rfl

@[simp] theorem Rel.to_fromHorn (d : Horn.Con (toTheory T) (Horn.ofAlgebra A)) :
    (Rel.fromHorn d).toHorn = d := by
  apply Horn.Con.ext
  intro a
  cases a with
  | eq => rfl
  | rel p _ => cases p

theorem Rel.toHorn_le (d e : Rel T A) : d.toHorn ≤ e.toHorn ↔ d ≤ e := by
  constructor
  · intro h x y k
    exact h (.eq x y) k
  · intro h a k
    cases a with
    | eq => exact h k
    | rel p _ => cases p

end UniversalAlgebra.Quasi
