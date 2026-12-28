import UniversalAlgebra.Horn.Structures
import Mathlib.ModelTheory.Semantics
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Hom.Monoid

namespace UniversalAlgebra.Horn.Mathlib
universe s r u v
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L} {B : Obj.{s,r,v} L}

abbrev language (L : Signature) : FirstOrder.Language := ⟨L.Func,L.Rel⟩
abbrev signature (M : FirstOrder.Language) : Signature := ⟨M.Functions,M.Relations⟩
abbrev toFO (A : Obj L) : (language L).Structure A := ⟨A.act,A.rel⟩
abbrev fromFO (M : FirstOrder.Language) (X : Type u) (m : M.Structure X) :
    Obj (signature M) := ⟨⟨X,Free.raw ⟨m.funMap⟩⟩,m.RelMap⟩

theorem fo_roundtrip (M : FirstOrder.Language) (X : Type u) (m : M.Structure X) :
    toFO (fromFO M X m) = m := rfl
theorem obj_roundtrip (A : Obj L) : fromFO (language L) A (toFO A) = A := rfl

def foHom (f : Hom A B) :
    @FirstOrder.Language.Hom (language L) A B (toFO A) (toFO B) :=
  letI := toFO A
  letI := toFO B
  ⟨f.toFun,f.map_op,f.preserve⟩

def foEmbedding (f : Hom A B) (h : f.Embeds) :
    @FirstOrder.Language.Embedding (language L) A B (toFO A) (toFO B) :=
  letI := toFO A
  letI := toFO B
  ⟨⟨f.toFun,fun _ _ e => h.1 e⟩,f.map_op,fun {_} p x => ⟨h.2 p x,f.preserve p x⟩⟩

def hornHom {M : FirstOrder.Language} {X : Type u} {Y : Type v}
    [m : M.Structure X] [n : M.Structure Y] (f : M.Hom X Y) :
    Hom (fromFO M X m) (fromFO M Y n) := ⟨⟨f.toFun,f.map_fun'⟩,f.map_rel'⟩

variable {n : Nat}
def term (L : Signature) {X : Type v} (ι : Fin n → X) :
    Term L.Func n → (language L).Term X
  | .var i => .var (ι i)
  | .app f t => .func f fun i => term L ι (t i)

def atom : Atom L n → (language L).Formula (Fin n)
  | .eq x y => .equal (term L Sum.inl x) (term L Sum.inl y)
  | .rel p t => .rel p fun i => term L Sum.inl (t i)

def chain (l : List (Atom L n)) (g : (language L).Formula (Fin n)) : (language L).Formula (Fin n) :=
  l.foldr (fun a b => FirstOrder.Language.BoundedFormula.imp (atom a) b) g
def clause (c : Clause L) := chain c.premises (atom c.goal)
def denial (d : Denial L) := chain d.premises .falsum

section
local instance objStr (A : Obj L) : (language L).Structure A := toFO A

theorem term_eval (A : Obj L) {X : Type v} (ι : Fin n → X) (ρ : X → A) (t : Term L.Func n) :
    (term L ι t).realize ρ = A.eval (ρ ∘ ι) t := by
  induction t with
  | var => rfl
  | app f t ih => exact congrArg (A.act f) (funext ih)

theorem atom_sat (A : Obj L) (ρ : Fin n → A) (a : Atom L n) :
    (atom a).Realize ρ ↔ Sat A ρ a := by
  let v := Sum.elim ρ (Fin.elim0 : Fin 0 → A)
  cases a with
  | eq x y =>
    change (term L Sum.inl x).realize v = (term L Sum.inl y).realize v ↔ _
    rw [term_eval,term_eval]
    rfl
  | rel p t =>
    change A.rel p (fun i => (term L Sum.inl (t i)).realize v) ↔ _
    simp only [term_eval]
    rfl

theorem chain_sat (A : Obj L) (ρ : Fin n → A) (l : List (Atom L n))
    (g : (language L).Formula (Fin n)) :
    (chain l g).Realize ρ ↔ ((∀ a ∈ l, Sat A ρ a) → g.Realize ρ) := by
  induction l with
  | nil => simp [chain]
  | cons a l ih =>
    change ((atom a).Realize ρ → (chain l g).Realize ρ) ↔ _
    rw [atom_sat,ih]
    simp only [List.forall_mem_cons, and_imp]

theorem clause_correct (A : Obj L) (c : Clause L) :
    (∀ ρ : Fin c.n → A, (clause c).Realize ρ) ↔ Holds A c := by
  simp only [clause,chain_sat,atom_sat,Holds,UniversalAlgebra.PositiveClause.Holds]
theorem denial_correct (A : Obj L) (d : Denial L) :
    (∀ ρ : Fin d.n → A, (denial d).Realize ρ) ↔ Avoid A d := by
  simp only [denial,chain_sat,Avoid]
  rfl
end

variable {X : Type u} {Y : Type v}

abbrev ofGroup (X : Type u) [_root_.Group X] : Horn.Group X where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  cancel := inv_mul_cancel

abbrev toGroup (G : Horn.Group X) : _root_.Group X where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.assoc
  one_mul := G.left
  mul_one := G.right
  inv_mul_cancel := G.cancel

theorem group_roundtrip (G : Horn.Group X) : @ofGroup X (toGroup G) = G := rfl

def groupHom [_root_.Group X] [_root_.Group Y] (f : X →* Y) :
    Hom (Horn.Group.toObj (ofGroup X)) (Horn.Group.toObj (ofGroup Y)) := by
  refine ⟨⟨f,?_⟩,fun {_} r => nomatch r⟩
  intro k s t
  cases s
  · exact map_one f
  · exact map_mul f _ _
  · exact map_inv f _

def monoidHom [_root_.Group X] [_root_.Group Y]
    (f : Hom (Horn.Group.toObj (ofGroup X)) (Horn.Group.toObj (ofGroup Y))) : X →* Y where
  toFun := f.toFun
  map_one' := f.map_op .one Fin.elim0
  map_mul' x y := f.map_op .mul (cons x (cons y nil))

abbrev ofGraph (G : SimpleGraph X) : Graph X :=
  ⟨G.Adj,G.symm.symm,fun _ => G.loopless.irrefl _⟩
def toGraph (G : Graph X) : SimpleGraph X :=
  ⟨G.adj,⟨G.sym⟩,⟨G.loop⟩⟩

theorem graph_roundtrip (G : SimpleGraph X) : toGraph (ofGraph G) = G := rfl
theorem graph_reverse (G : Graph X) : ofGraph (toGraph G) = G := rfl

def ofGraphHom {G : SimpleGraph X} {H : SimpleGraph Y} (f : G.Hom H) :
    Hom (Graph.toObj (ofGraph G)) (Graph.toObj (ofGraph H)) := by
  refine ⟨⟨f,fun {_} s => nomatch s⟩,?_⟩
  intro k p t
  cases p
  exact f.map_rel'

def toGraphHom {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : Hom (Graph.toObj (ofGraph G)) (Graph.toObj (ofGraph H))) : G.Hom H :=
  ⟨f.toFun,fun {x y} => f.preserve .adj (cons x (cons y nil))⟩

abbrev ofOrdered (X : Type u) [Monoid X] [PartialOrder X] [MulLeftMono X] [MulRightMono X] :
    Pomonoid X where
  unit := 1
  mul := (· * ·)
  le := (· ≤ ·)
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  refl := le_refl
  trans _ _ _ := le_trans
  antisymm _ _ := le_antisymm
  monoL _ _ z h := mul_le_mul_right h z
  monoR _ _ z h := mul_le_mul_left h z

abbrev orderedMonoid (P : Pomonoid X) : Monoid X where
  one := P.unit
  mul := P.mul
  mul_assoc := P.assoc
  one_mul := P.left
  mul_one := P.right

abbrev orderedOrder (P : Pomonoid X) : PartialOrder X where
  le := P.le
  le_refl := P.refl
  le_trans := P.trans
  le_antisymm := P.antisymm

theorem orderedLeft (P : Pomonoid X) :
    letI := orderedMonoid P
    letI := orderedOrder P
    MulLeftMono X := ⟨fun z {x y} => P.monoL x y z⟩
theorem orderedRight (P : Pomonoid X) :
    letI := orderedMonoid P
    letI := orderedOrder P
    MulRightMono X := ⟨fun z {x y} => P.monoR x y z⟩

theorem ordered_roundtrip (P : Pomonoid X) :
    @ofOrdered X (orderedMonoid P) (orderedOrder P) (orderedLeft P) (orderedRight P) = P := rfl

section
variable [Monoid X] [PartialOrder X] [MulLeftMono X] [MulRightMono X]
variable [Monoid Y] [PartialOrder Y] [MulLeftMono Y] [MulRightMono Y]

def ofOrderHom (f : X →*o Y) :
    Hom (Pomonoid.toObj (ofOrdered X)) (Pomonoid.toObj (ofOrdered Y)) := by
  refine ⟨⟨f,?_⟩,?_⟩
  · intro n p t
    cases p
    · exact map_one f
    · exact map_mul f _ _
  · intro n p t h
    cases p
    exact f.monotone' h

def toOrderHom (f : Hom (Pomonoid.toObj (ofOrdered X)) (Pomonoid.toObj (ofOrdered Y))) :
    X →*o Y where
  toFun := f.toFun
  map_one' := f.map_op .unit Fin.elim0
  map_mul' x y := f.map_op .mul (cons x (cons y nil))
  monotone' := fun {x y} => f.preserve .le (cons x (cons y nil))

theorem orderHom_roundtrip (f : X →*o Y) : toOrderHom (ofOrderHom f) = f := rfl
end

def hornEmbedding {M : FirstOrder.Language} {X : Type u} {Y : Type v}
    [m : M.Structure X] [n : M.Structure Y] (f : M.Embedding X Y) :
    {g : Hom (fromFO M X m) (fromFO M Y n) // g.Embeds} :=
  ⟨⟨⟨f.toFun,f.map_fun'⟩,fun {_} p t => (f.map_rel' p t).mpr⟩,
    fun _ _ e => f.injective e,fun {_} p t => (f.map_rel' p t).mp⟩

noncomputable def closeFormula (φ : (language L).Formula (Fin n)) : (language L).Sentence :=
  (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iAlls (Fin n)

def foTheory (U : Universal L) : (language L).Theory :=
  ⟨fun σ => (∃ c, U.positive c ∧ closeFormula (clause c) = σ) ∨
           (∃ d, U.forbidden d ∧ closeFormula (denial d) = σ)⟩

attribute [local instance] objStr
open FirstOrder.Language in
theorem close_correct (A : Obj L) (φ : (language L).Formula (Fin n)) :
    (closeFormula φ).Realize A ↔ ∀ ρ : Fin n → A, φ.Realize ρ := by
  simp only [closeFormula,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel]
  rfl

theorem theory_correct (A : Obj L) (U : Universal L) :
    (foTheory U).Model A ↔ U.Models A := by
  constructor
  · intro h
    exact ⟨fun c k => (clause_correct A c).mp ((close_correct A _).mp
      (h.realize_of_mem _ (Or.inl ⟨c,k,rfl⟩))),
      fun d k => (denial_correct A d).mp ((close_correct A _).mp
      (h.realize_of_mem _ (Or.inr ⟨d,k,rfl⟩)))⟩
  · intro h
    constructor
    rintro σ (⟨c,k,rfl⟩|⟨d,k,rfl⟩)
    · exact (close_correct A _).mpr ((clause_correct A c).mpr (h.1 c k))
    · exact (close_correct A _).mpr ((denial_correct A d).mpr (h.2 d k))

/-- A disjunction of atoms, including the empty disjunction. -/
def alternatives (l : List (Atom L n)) : (language L).Formula (Fin n) :=
  l.foldr (fun a b => atom a ⊔ b) .falsum

theorem alternatives_correct (A : Obj L) (ρ : Fin n → A) (l : List (Atom L n)) :
    (alternatives l).Realize ρ ↔ ∃ a ∈ l, Sat A ρ a := by
  induction l with
  | nil =>
    change False ↔ _
    simp
  | cons a l ih =>
    change (atom a ⊔ alternatives l).Realize ρ ↔ _
    rw [FirstOrder.Language.Formula.realize_sup,atom_sat,ih]
    simp

def universalFormula (c : UniversalClause L) :=
  chain c.premises (alternatives c.conclusions)

theorem universal_correct (A : Obj L) (c : UniversalClause L) :
    (closeFormula (universalFormula c)).Realize A ↔ UC.Holds A c := by
  rw [close_correct]
  simp only [universalFormula,chain_sat,alternatives_correct,UC.Holds,UC.At]

def universalTheory (T : UC.Theory L) : (language L).Theory :=
  ⟨fun σ => ∃ c, T c ∧ closeFormula (universalFormula c) = σ⟩

theorem universalTheory_correct (A : Obj L) (T : UC.Theory L) :
    (universalTheory T).Model A ↔ UC.Models T A := by
  constructor
  · exact fun h c k => (universal_correct A c).mp (h.realize_of_mem _ ⟨c,k,rfl⟩)
  · intro h
    constructor
    rintro σ ⟨c,k,rfl⟩
    exact (universal_correct A c).mpr (h c k)
end UniversalAlgebra.Horn.Mathlib
