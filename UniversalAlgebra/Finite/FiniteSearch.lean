import UniversalAlgebra.Finite.Enumeration
import UniversalAlgebra.Morphism.Isomorphism
namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u}
/-- The computational form uses a covering list of symbols, including constants. -/
structure Checks (S : Nat → Type u) where
  every : ∀ p : (Σ n, S n) → Prop, [DecidablePred p] → Decidable (∀ i, p i)
def symbols (e : Enum (Σ n, S n)) : Checks S := ⟨fun p => e.all p⟩
noncomputable def oracle (S : Nat → Type u) : Checks S :=
  ⟨fun _ => Classical.propDecidable _⟩

structure Table (S : Nat → Type u) where
  alg : Alg S
  el : Enum alg.carrier
  eq : DecidableEq alg.carrier

namespace Table
instance : CoeSort (Table S) (Type u) := ⟨fun D => D.alg.carrier⟩
variable (D : Table S)
abbrev op {n} (f : S n) (x : Fin n → D) := @Ops.act S _ D.alg.model.ops n f x

def StableSet (p : D → Bool) :=
  ∀ i : Σ n, S n, ∀ x : Fin i.1 → D, (∀ j, p (x j) = true) → p (D.op i.2 x) = true

def subTest (c : Checks S) (p : D → Bool) : Decidable (D.StableSet p) :=
  @Checks.every S c _ (fun i => (D.el.tuples i.1).all _)

abbrev Domain := {p : D → Bool // D.StableSet p}

def domains (c : Checks S) : Enum D.Domain := by
  letI := D.eq
  letI := D.subTest c
  exact (D.el.maps Enum.bool).select D.StableSet

def sub (p : D.Domain) : Table S := by
  letI := D.eq
  let P := fun x => p.val x = true
  have hp : @Closed _ S D.alg.model.ops P := fun {_} f x h => p.property ⟨_,f⟩ x h
  exact ⟨⟨Subtype P,D.alg.model.sub P hp⟩,D.el.select P,inferInstanceAs (DecidableEq (Subtype P))⟩

def inclusion (p : D.Domain) : Algebra.Hom (D.sub p).alg D.alg :=
  ⟨Subtype.val,fun {_} _ _ => rfl⟩

def Compatible (f : D → D) :=
  ∀ i : Σ n, S n, ∀ x y : Fin i.1 → D, (∀ j, f (x j) = f (y j)) →
    f (D.op i.2 x) = f (D.op i.2 y)

def blockTest (c : Checks S) (f : D → D) : Decidable (D.Compatible f) := by
  letI := D.eq
  refine @Checks.every S c _ ?_
  intro i
  refine @Enum.all _ (D.el.tuples i.1) _ ?_
  intro x
  refine @Enum.all _ (D.el.tuples i.1) _ ?_
  intro y
  exact inferInstance

abbrev Block := {f : D → D // D.Compatible f}
def con (p : D.Block) : Congruence D.alg.model where
  r x y := p.val x = p.val y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible f x y h := p.property ⟨_,f⟩ x y h

theorem realizes (d : Congruence D.alg.model) : ∃ p : D.Block, D.con p = d := by
  obtain ⟨s,k⟩ := Classical.skolem.mp d.mkQ_surjective
  let f := s ∘ d.mkQ.toFun
  have eq (x y) : f x = f y ↔ d.r x y := by
    rw [← d.mkQ_eq_mkQ]
    constructor
    · intro e
      exact (k _).symm.trans ((congrArg d.mkQ.toFun e).trans (k _))
    · exact congrArg s
  have g : D.Compatible f := fun i x y h => (eq _ _).mpr
    (d.compatible i.2 x y fun j => (eq _ _).mp (h j))
  exact ⟨⟨f,g⟩,Congruence.ext eq⟩

def blocks (c : Checks S) : Enum D.Block := by
  letI := D.eq
  letI := D.blockTest c
  exact (D.el.maps D.el).select D.Compatible

end Table
namespace Enum
variable {A : Type u} [DecidableEq A]
def nub : List A → List A
  | [] => []
  | x::L => let M := nub L; if x ∈ M then M else x::M
theorem mem_nub (x : A) (L : List A) : x ∈ nub L ↔ x ∈ L := by
  induction L with
  | nil => exact Iff.rfl
  | cons y L ih =>
    simp only [nub]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun e => e.elim (fun k => ih.mp (k.symm ▸ h)) id⟩
    · simp [ih]
theorem nodup_nub (L : List A) : (nub L).Nodup := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    simp only [nub]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩
def unique (e : Enum A) : Enum A :=
  ⟨nub e.items,fun x => (mem_nub _ _).mpr (e.covers x)⟩
theorem unique_nodup (e : Enum A) : e.unique.items.Nodup := nodup_nub _
end Enum

namespace Partition
variable {A : Type u} [DecidableEq A]

def put (x b : A) (f : A → A) := fun z => if z = x then b else f z

/-- Insert x into a new block or one of the existing blocks. -/
def labels : List A → List (A → A)
  | [] => [id]
  | x::L => (labels L).flatMap fun f =>
      (x :: L.filter (fun y => decide (f y = y))).map fun b => put x b f

theorem complete (r : A → A → Prop) (h : Equivalence r) (L : List A) (nd : L.Nodup) :
    ∃ f ∈ labels L, (∀ y ∈ L, f y ∈ L ∧ f (f y) = f y) ∧
      ∀ y ∈ L, ∀ z ∈ L, f y = f z ↔ r y z := by
  induction L with
  | nil => exact ⟨id,by simp [labels]⟩
  | cons x L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨f,hf,fixf,eq⟩ := ih nd
    have step : ∃ b ∈ x :: L.filter (fun y => decide (f y = y)),
        ∀ z ∈ L, b = f z ↔ r x z := by
      by_cases k : ∃ y ∈ L, r x y
      · obtain ⟨y,hy,t⟩ := k
        refine ⟨f y,List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨(fixf y hy).1,decide_eq_true (fixf y hy).2⟩),?_⟩
        intro z hz
        rw [eq y hy z hz]
        exact ⟨h.trans t,h.trans (h.symm t)⟩
      · refine ⟨x,by simp,fun z hz => ⟨fun e => False.elim (fresh (e.symm ▸ (fixf z hz).1)),
          fun t => False.elim (k ⟨z,hz,t⟩)⟩⟩
    obtain ⟨b,hb,hbz⟩ := step
    have old (z) (hz : z ∈ L) : put x b f z = f z := ite_eq_right (by rintro rfl; contradiction)
    have new : put x b f x = b := ite_eq_left rfl
    refine ⟨put x b f,List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [new]
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ⟨by simp,new⟩
        obtain ⟨t,k⟩ := List.mem_filter.mp hb
        exact ⟨List.mem_cons_of_mem _ t,(old _ t).trans (of_decide_eq_true k)⟩
      · rw [old _ hy]
        exact ⟨List.mem_cons_of_mem _ (fixf _ hy).1,
          (old _ (fixf _ hy).1).trans (fixf _ hy).2⟩
    · intro y hy z hz
      rcases List.mem_cons.mp hy with rfl|hy1 <;> rcases List.mem_cons.mp hz with rfl|hz1
      · exact iff_of_true rfl (h.refl _)
      · rw [new,old _ hz1,hbz _ hz1]
      · rw [new,old _ hy1,eq_comm,hbz _ hy1]
        exact ⟨h.symm,h.symm⟩
      · rw [old _ hy1,old _ hz1,eq _ hy1 _ hz1]
end Partition

namespace Table
variable (D : Table S)
def canonical (c : Checks S) : List D.Block := by
  letI := D.eq
  letI := D.blockTest c
  exact (Partition.labels D.el.unique.items).filterMap fun f =>
    if h : D.Compatible f then some ⟨f,h⟩ else none

theorem canonical_cover (c : Checks S) (d : Congruence D.alg.model) :
    ∃ p ∈ D.canonical c, D.con p = d := by
  letI := D.eq
  obtain ⟨f,hf,_,k⟩ := Partition.complete d.r d.iseqv _ D.el.unique_nodup
  have eq (x y : D) := k x (D.el.unique.covers x) y (D.el.unique.covers y)
  have good : D.Compatible f := fun i x y h =>
    (eq _ _).mpr (d.compatible i.2 x y (fun j => (eq _ _).mp (h j)))
  exact ⟨⟨f,good⟩,List.mem_filterMap.mpr ⟨f,hf,by simp [good]⟩,Congruence.ext eq⟩

def congruences (c : Checks S) : Enum (Congruence D.alg.model) :=
  ⟨(D.canonical c).map D.con,fun d => List.mem_map.mpr (D.canonical_cover c d)⟩

def quotient (p : D.Block) : Table S := by
  letI := D.eq
  let d := D.con p
  let dec : DecidableEq d.Quotient := fun x y =>
    Quotient.recOnSubsingleton₂ (motive := fun x y => Decidable (x = y)) x y
      (fun i j => decidable_of_iff (p.val i = p.val j) (d.mkQ_eq_mkQ (x := i) (y := j)).symm)
  letI := dec
  let L := D.el.mapOnto d.mkQ.toFun d.mkQ_surjective
  exact ⟨⟨_,d.quotientModel⟩,⟨L.items.eraseDups,fun x => List.mem_eraseDups.mpr (L.covers x)⟩,dec⟩

/-- Reuse one list of kernels for every candidate monolith pair. -/
def siFrom (parts : List D.Block)
    (cover : ∀ d : Congruence D.alg.model, ∃ p ∈ parts, D.con p = d) : Decidable (SI D.alg.model) := by
  letI := D.eq
  let P := fun x y : D => ∀ p ∈ parts,
    (∃ i j : D, i ≠ j ∧ p.val i = p.val j) → p.val x = p.val y
  have e : (∃ x y : D, x ≠ y ∧ P x y) ↔ SI D.alg.model := by
    rw [si_iff_pair]
    constructor
    · rintro ⟨x,y,h,k⟩
      refine ⟨x,y,h,?_⟩
      intro d hd
      obtain ⟨p,hp,rfl⟩ := cover d
      apply k p hp
      apply Classical.byContradiction
      intro bad
      exact hd fun i j g => Congruence.bot_iff.mpr
        (Classical.byContradiction fun ne => bad ⟨i,j,ne,g⟩)
    · rintro ⟨x,y,h,k⟩
      refine ⟨x,y,h,?_⟩
      rintro p _ ⟨i,j,g,l⟩
      exact k (D.con p) fun le => g (Congruence.bot_iff.mp (le (x := i) (y := j) l))
  refine @decidable_of_iff _ _ e ?_
  refine @Enum.some _ D.el _ ?_
  intro x
  refine @Enum.some _ D.el _ ?_
  intro y
  haveI : Decidable (P x y) := by
    refine @List.decidableBAll _ _ ?_ _
    intro p
    haveI : Decidable (∃ i j : D, i ≠ j ∧ p.val i = p.val j) := by
      refine @Enum.some _ D.el _ ?_
      intro i
      exact D.el.some _
    exact inferInstance
  exact inferInstance

def siTest (c : Checks S) : Decidable (SI D.alg.model) :=
  D.siFrom (D.canonical c) (D.canonical_cover c)
end Table
end UniversalAlgebra.Search

namespace UniversalAlgebra.Search
open Birkhoff
universe u
variable {S : Nat → Type u}
namespace Table
variable (D E : Table S)

def isHom (f : D → E) :=
  ∀ i : Σ n, S n, ∀ x : Fin i.1 → D, f (D.op i.2 x) = E.op i.2 (f ∘ x)

def homTest (c : Checks S) (f : D → E) : Decidable (D.isHom E f) := by
  letI := E.eq
  refine @Checks.every S c _ ?_
  intro i
  exact (D.el.tuples i.1).all _

def homs (c : Checks S) : Enum (Algebra.Hom D.alg E.alg) := by
  letI := D.eq
  letI := D.homTest E c
  let H := (D.el.maps E.el).select (D.isHom E)
  exact H.mapOnto (fun f => ⟨f.val,fun {_} op x => f.property ⟨_,op⟩ x⟩)
    (fun g => ⟨⟨g.toFun,fun i => g.map_op i.2⟩,rfl⟩)

def isos (c : Checks S) : Enum (Iso D.alg.model E.alg.model) := by
  letI := D.eq
  letI := E.eq
  let H := D.homs E c
  let G := E.homs D c
  let P := fun z : Algebra.Hom D.alg E.alg × Algebra.Hom E.alg D.alg =>
    (∀ x, z.2 (z.1 x) = x) ∧ (∀ y, z.1 (z.2 y) = y)
  letI : DecidablePred P := fun z => by
    letI := D.el.all (fun x => z.2 (z.1 x) = x)
    letI := E.el.all (fun y => z.1 (z.2 y) = y)
    unfold P
    exact inferInstance
  let L : Enum (Algebra.Hom D.alg E.alg × Algebra.Hom E.alg D.alg) :=
    ⟨H.items.flatMap (fun f => G.items.map (fun g => (f,g))),
      fun z => List.mem_flatMap.mpr ⟨_,H.covers z.1,List.mem_map.mpr ⟨_,G.covers z.2,rfl⟩⟩⟩
  exact (L.select P).mapOnto (fun z =>
    ⟨z.val.1,z.val.2,Hom.ext z.property.1,Hom.ext z.property.2⟩)
    (fun e => ⟨⟨(e.hom,e.inv),e.inv_hom_apply,e.hom_inv_apply⟩,rfl⟩)
end Table
end UniversalAlgebra.Search
