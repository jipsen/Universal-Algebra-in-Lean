import UniversalAlgebra.Horn.Subdirect
import UniversalAlgebra.Finite.Enumeration
import UniversalAlgebra.Horn.Universal

namespace UniversalAlgebra.Horn.Finite
open Search
universe u
variable {L : Signature.{0,0}}

structure Alphabet (L : Signature.{0,0}) where
  funcs : Enum (Σ n, L.Func n)
  rels : Enum (Σ n, L.Rel n)
  feq : ∀ n, DecidableEq (L.Func n)
  req : ∀ n, DecidableEq (L.Rel n)

structure Table (L : Signature.{0,0}) where
  obj : Obj.{0,0,0} L
  el : Enum obj.alg.carrier
  eq : DecidableEq obj.alg.carrier
  test : ∀ {n} (p : L.Rel n) (t : Fin n → obj), Decidable (obj.rel p t)

def tab {m} (f : Slot L.Func (Fin m) → Fin m) (g : Slot L.Rel (Fin m) → Bool) :
    Table L where
  obj := ⟨⟨Fin m,Free.raw ⟨fun {n} op t => f ⟨n,op,t⟩⟩⟩,fun {n} p t => g ⟨n,p,t⟩ = true⟩
  el := Enum.fin m
  eq := inferInstanceAs (DecidableEq (Fin m))
  test := fun {n} p t => inferInstanceAs (Decidable (g ⟨n,p,t⟩ = true))

local instance {n m : Nat} : DecidableEq (Fin n → Fin m) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨fun h => funext h,fun h => congrFun h⟩

def tables (s : Alphabet L) (m : Nat) : List (Table L) := by
  letI := s.feq
  letI := s.req
  let e := Enum.fin m
  let fs := (slots s.funcs e).maps e
  let rs := (slots s.rels e).maps Enum.bool
  exact fs.items.flatMap fun f => rs.items.map (tab (L := L) f)

theorem covers (s : Alphabet L) (m : Nat) (f : Slot L.Func (Fin m) → Fin m)
    (g : Slot L.Rel (Fin m) → Bool) : tab (L := L) f g ∈ tables s m := by
  letI := s.feq
  letI := s.req
  let e := Enum.fin m
  exact List.mem_flatMap.mpr ⟨f,((slots s.funcs e).maps e).covers _,
    List.mem_map.mpr ⟨g,((slots s.rels e).maps Enum.bool).covers _,rfl⟩⟩

variable (D E : Table L)
def atomTest {n} (ρ : Fin n → D.obj) (a : Atom L n) : Decidable (Sat D.obj ρ a) := by
  unfold Sat
  cases a.map (D.obj.eval ρ) with
  | eq x y => exact D.eq x y
  | rel p x => exact D.test p x

def clauseTest (c : Clause L) : Decidable (Holds D.obj c) := by
  refine @Enum.all _ (D.el.tuples c.n) _ fun ρ => ?_
  letI := atomTest D ρ
  exact inferInstance

def denialTest (d : Denial L) : Decidable (Avoid D.obj d) := by
  refine @Enum.all _ (D.el.tuples d.n) _ fun ρ => ?_
  letI := atomTest D ρ
  exact inferInstance

def spec (cs : List (Clause L)) (ds : List (Denial L)) : Universal L :=
  ⟨fun c => c ∈ cs,fun d => d ∈ ds⟩

def modelTest (cs : List (Clause L)) (ds : List (Denial L)) :
    Decidable ((spec cs ds).Models D.obj) := by
  letI := clauseTest D
  letI := denialTest D
  change Decidable ((∀ c ∈ cs, Holds D.obj c) ∧ (∀ d ∈ ds, Avoid D.obj d))
  exact inferInstance

def models (s : Alphabet L) (m : Nat) (cs : List (Clause L)) (ds : List (Denial L)) :=
  (tables s m).filter fun t => @decide _ (modelTest t cs ds)

theorem mem_models (s : Alphabet L) (m : Nat) (cs : List (Clause L)) (ds : List (Denial L)) :
    D ∈ models s m cs ds ↔ D ∈ tables s m ∧ (spec cs ds).Models D.obj := by
  simp [models]

def IsMap (f : D.obj → E.obj) :=
  (∀ i : Σ n, L.Func n, ∀ x : Fin i.1 → D.obj, f (D.obj.act i.2 x) = E.obj.act i.2 (f ∘ x)) ∧
  (∀ i : Σ n, L.Rel n, ∀ x : Fin i.1 → D.obj, D.obj.rel i.2 x → E.obj.rel i.2 (f ∘ x))

def mapTest (s : Alphabet L) (f : D.obj → E.obj) : Decidable (IsMap D E f) := by
  letI := E.eq
  haveI : Decidable (∀ i : Σ n, L.Func n, ∀ x : Fin i.1 → D.obj,
      f (D.obj.act i.2 x) = E.obj.act i.2 (f ∘ x)) :=
    @Enum.all _ s.funcs _ fun i => (D.el.tuples i.1).all _
  haveI : Decidable (∀ i : Σ n, L.Rel n, ∀ x : Fin i.1 → D.obj,
      D.obj.rel i.2 x → E.obj.rel i.2 (f ∘ x)) := by
    refine @Enum.all _ s.rels _ fun i => @Enum.all _ (D.el.tuples i.1) _ fun t => ?_
    letI := D.test i.2 t
    letI := E.test i.2 (f ∘ t)
    exact inferInstance
  unfold IsMap
  exact inferInstance

def homs (s : Alphabet L) : Enum (Hom D.obj E.obj) := by
  letI := D.eq
  letI := mapTest D E s
  let e := (D.el.maps E.el).select (IsMap D E)
  exact e.mapOnto (fun f => ⟨⟨f.val,fun {n} op => f.property.1 ⟨n,op⟩⟩,
    fun {n} p => f.property.2 ⟨n,p⟩⟩)
    fun g => ⟨⟨g.toFun,fun i => g.map_op i.2,fun i => g.preserve i.2⟩,rfl⟩

def Same (A B : Obj.{0,0,0} L) := ∃ f : Hom A B, f.Embeds ∧ f.Onto

def injectiveTest (f : Hom D.obj E.obj) : Decidable (∀ ⦃x y⦄, f x = f y → x = y) := by
  letI := D.eq
  letI := E.eq
  haveI : Decidable (∀ x y, f x = f y → x = y) := @Enum.all _ D.el _ fun _ => D.el.all _
  exact decidable_of_iff (∀ x y, f x = f y → x = y)
    ⟨fun h x y => h x y,fun h _ _ e => h e⟩

def surjectiveTest (f : Hom D.obj E.obj) : Decidable f.Onto := by
  letI := E.eq
  exact @Enum.all _ E.el _ fun _ => D.el.some _

def strongTest (s : Alphabet L) (f : Hom D.obj E.obj) : Decidable f.Strong := by
  let Q := ∀ i : Σ n, L.Rel n, ∀ x : Fin i.1 → D.obj, E.obj.rel i.2 (f.toFun ∘ x) → D.obj.rel i.2 x
  haveI : Decidable Q := by
    refine @Enum.all _ s.rels _ fun i => @Enum.all _ (D.el.tuples i.1) _ fun t => ?_
    letI := D.test i.2 t
    letI := E.test i.2 (f.toFun ∘ t)
    exact inferInstance
  exact decidable_of_iff Q ⟨fun h {n} p => h ⟨n,p⟩,fun h i => h i.2⟩

def embeddingTest (s : Alphabet L) (f : Hom D.obj E.obj) : Decidable f.Embeds := by
  letI := injectiveTest D E f
  letI := strongTest D E s f
  unfold Hom.Embeds
  exact inferInstance

def isomorphismTest (s : Alphabet L) (f : Hom D.obj E.obj) : Decidable (f.Embeds ∧ f.Onto) := by
  letI := embeddingTest D E s f
  letI := surjectiveTest D E f
  exact inferInstance

def embedTest (s : Alphabet L) : Decidable (∃ f : Hom D.obj E.obj, f.Embeds) :=
  @Enum.some _ (homs D E s) _ (embeddingTest D E s)

def isoTest (s : Alphabet L) : Decidable (Same D.obj E.obj) :=
  @Enum.some _ (homs D E s) _ (isomorphismTest D E s)

def unique (s : Alphabet L) : List (Table L) → List (Table L)
  | [] => []
  | d::l => let m := unique s l
            if m.any (fun e => @decide _ (isoTest d e s)) then m else d::m

theorem unique_cover (s : Alphabet L) (l : List (Table L)) (h : D ∈ l) :
    ∃ E ∈ unique s l, Same D.obj E.obj := by
  induction l with
  | nil => contradiction
  | cons d l ih =>
    simp only [unique]
    rcases List.mem_cons.mp h with rfl|t
    · split
      · rename_i k
        obtain ⟨e,m,b⟩ := List.any_eq_true.mp k
        exact ⟨e,m,@of_decide_eq_true _ (isoTest D e s) b⟩
      · exact ⟨_,List.mem_cons_self,Hom.identity _,
          ⟨fun _ _ h => h,fun {_} _ _ h => h⟩,fun y => ⟨y,rfl⟩⟩
    obtain ⟨e,m,b⟩ := ih t
    exact ⟨e,by split <;> simp [m],b⟩

theorem unique_distinct (s : Alphabet L) (l : List (Table L)) :
    (unique s l).Pairwise (fun a b => ¬ Same a.obj b.obj) := by
  induction l with
  | nil => exact .nil
  | cons d l ih =>
    simp only [unique]
    split
    · exact ih
    rename_i h
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro e m b
    exact h (List.any_eq_true.mpr ⟨e,m,@decide_eq_true _ (isoTest d e s) b⟩)

/-- Coverage is independent of the chosen numbering of the input structure. -/
theorem classified (s : Alphabet L) (m : Nat) (cs : List (Clause L)) (ds : List (Denial L))
    (A : Obj.{0,0,0} L) (i : A → Fin m) (j : Fin m → A)
    (ji : ∀ x, j (i x) = x) (ij : ∀ y, i (j y) = y) (h : (spec cs ds).Models A) :
    ∃ E ∈ unique s (models s m cs ds), Same A E.obj := by
  classical
  let f : Slot L.Func (Fin m) → Fin m := fun ⟨_,p,t⟩ => i (A.act p (j ∘ t))
  let g : Slot L.Rel (Fin m) → Bool := fun ⟨_,p,t⟩ => decide (A.rel p (j ∘ t))
  let D := tab (L := L) f g
  have inv {n} (t : Fin n → A) : j ∘ (i ∘ t) = t := funext fun k => ji _
  let b : Hom D.obj A := {
    toFun := j
    map_op := fun {_} p t => ji _
    preserve := fun {_} _ _ k => of_decide_eq_true k }
  have emb : b.Embeds := by
    refine ⟨fun x y e => (ij x).symm.trans ((congrArg i e).trans (ij y)),?_⟩
    exact fun {_} _ _ k => decide_eq_true k
  have mem : D ∈ models s m cs ds :=
    (mem_models D s m cs ds).mpr ⟨covers s m f g,fun c e => sub_holds b emb (h.1 c e),
      fun d e => avoid_sub b (h.2 d e)⟩
  obtain ⟨E,k,q,eq,sq⟩ := unique_cover D s _ mem
  let a : Hom A D.obj := {
    toFun := i
    map_op := fun {_} p t => congrArg (fun v => i (A.act p v)) (inv t).symm
    preserve := fun {_} p t e => decide_eq_true (show A.rel p (j ∘ (i ∘ t)) by rw [inv]; exact e) }
  refine ⟨E,k,q.comp a,⟨?_,?_⟩,?_⟩
  · intro x y e
    exact (ji x).symm.trans ((congrArg j (eq.1 e)).trans (ji y))
  · intro n p t e
    have z : A.rel p (j ∘ (i ∘ t)) := b.preserve p _ (eq.2 p (i ∘ t) e)
    rwa [inv] at z
  · intro y
    obtain ⟨x,rfl⟩ := sq y
    exact ⟨j x,congrArg q.toFun (ij x)⟩
end UniversalAlgebra.Horn.Finite
