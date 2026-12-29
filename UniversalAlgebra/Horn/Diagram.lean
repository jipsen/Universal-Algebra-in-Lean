import UniversalAlgebra.Horn.Products

namespace UniversalAlgebra.Horn
universe s r u v
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L} {B : Obj.{s,r,v} L}

inductive Row (A : Obj L) where
  | op {k} (f : L.Func k) (t : Fin k → A)
  | rel {k} (p : L.Rel k) (t : Fin k → A) (h : A.rel p t)

def Row.support : Row A → List A
  | .op f t => A.act f t :: List.ofFn t
  | .rel _ t _ => List.ofFn t

def Row.code {n} (e : A → Fin n) : Row A → Atom L n
  | .op f t => .eq (.var (e (A.act f t))) (.app f fun i => .var (e (t i)))
  | .rel p t _ => .rel p fun i => .var (e (t i))

def Row.OK (B : Obj L) (g : A → B) : Row A → Prop
  | .op f t => g (A.act f t) = B.act f (g ∘ t)
  | .rel p t _ => B.rel p (g ∘ t)

theorem Row.eval_code {n} (e : A → Fin n) (ρ : Fin n → B) (w : Row A) :
    Sat B ρ (Row.code e w) ↔ Row.OK B (ρ ∘ e) w := by cases w <;> rfl

theorem Row.realize {n} (e : A → Fin n) (d : Fin n → A) (w : Row A)
    (k : ∀ x ∈ w.support, d (e x) = x) : Sat A d (Row.code e w) := by
  rw [Row.eval_code]
  cases w with
  | op f t =>
    change d (e (A.act f t)) = A.act f (fun i => d (e (t i)))
    rw [k _ (by simp [Row.support])]
    exact congrArg (A.act f) (funext fun i => (k _ (by simp [Row.support])).symm)
  | rel p t h =>
    change A.rel p (fun i => d (e (t i)))
    rw [show (fun i => d (e (t i))) = t from funext fun i => k _ (by simp [Row.support])]
    exact h

def Fact.support {X : Type u} : Fact L X → List X
  | .eq x y => [x,y]
  | .rel _ t => List.ofFn t

theorem Fact.fix {X : Type u} (a : Fact L X) (f : X → X)
    (h : ∀ x ∈ a.support, f x = x) : a.map f = a := by
  cases a with
  | eq x y => simp [Fact.map,h x (by simp [support]),h y (by simp [support])]
  | rel p t =>
    have g : f ∘ t = t := funext fun i => h _ (by simp [support])
    simp [Fact.map,g]

theorem local_map {K : ClassOf.{s,r,v} L} (h : Models (Laws K) A)
    (a : Fact L A) (n : ¬ A.trueAt a) (l : List (Row A)) :
    ∃ B, K B ∧ ∃ g : A → B, ¬ B.trueAt (a.map g) ∧ ∀ w ∈ l, Row.OK B g w := by
  obtain ⟨m,e,d,k⟩ := TermOn.finiteCodes (a.support ++ l.flatMap Row.support)
  let c : Clause L := ⟨m,l.map (Row.code e),a.map (Term.var ∘ e)⟩
  apply Classical.byContradiction
  intro bad
  have law : Laws K c := by
    intro B b ρ g
    change B.trueAt ((a.map (Term.var ∘ e)).map (B.eval ρ))
    rw [Fact.map_map]
    apply Classical.byContradiction
    intro z
    apply bad
    refine ⟨B,b,ρ ∘ e,?_,fun w t => (Row.eval_code e ρ w).mp
      (g _ (List.mem_map.mpr ⟨w,t,rfl⟩))⟩
    exact z
  have p : ∀ t ∈ c.premises, Sat A d t := by
    intro t ht
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp ht
    exact Row.realize e d w fun x hx => k x (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨w,g,hx⟩))
  have z : A.trueAt ((a.map (Term.var ∘ e)).map (A.eval d)) := h c law d p
  rw [Fact.map_map,Fact.fix a (A.eval d ∘ Term.var ∘ e) (fun x hx => k x (List.mem_append_left _ hx))] at z
  exact n z

/-- A family respecting each positive row almost everywhere induces a homomorphism. -/
def diagramHom {I : Type u} {M : Obj.{s,r,u} L} (U : Ultra I)
    (B : I → Obj.{s,r,u} L) (g : ∀ i, M → B i)
    (row : ∀ w : Row M, U.mem (fun i => Row.OK (B i) (g i) w)) :
    Hom M (ultra U B) := by
  let d := agreement U B
  let t : M → pi B := fun x i => g i x
  exact {
    toFun := d.q.toFun ∘ t
    map_op := by
      intro m op x
      apply Eq.trans _ (d.q.map_op op (t ∘ x))
      apply d.eqPart.mkQ_eq_mkQ.mpr
      exact row (.op op x)
    preserve := by
      intro m p x z
      apply (d.exact_q (.rel p (t ∘ x))).mpr
      exact row (.rel p x z) }

variable {K : ClassOf.{s,r,max s r u} L} {M : Obj.{s,r,max s r u} L}
theorem separates_ultra (h : Models (Laws K) M) : Separates (ℙᵤ K) M := by
  intro a n
  obtain ⟨U,B,b,g,k,row⟩ := IndexFilter.realizeDiagram K
    (fun D (f : M → D) => ¬ D.trueAt (a.map f)) (fun D f (w : Row M) => Row.OK D f w)
    (local_map h a n)
  let d := agreement U B
  let t : M → pi B := fun x i => g i x
  let f := diagramHom U B g row
  refine ⟨_,⟨_,B,U,b,rfl⟩,f,?_⟩
  intro e
  have z : d.quotient.trueAt ((a.map t).map d.q.toFun) := by
    rw [Fact.map_map]
    exact e
  have g' := (d.exact_q _).mp z
  change U.mem (fun i => (B i).trueAt ((a.map t).map (proj B i).toFun)) at g'
  obtain ⟨i,p⟩ := U.witness g'
  rw [Fact.map_map] at p
  exact k i p

theorem generated (K : ClassOf.{s,r,max s r u} L) :
    ℚ K = (Models (Laws K) : ClassOf.{s,r,max s r u} L) := by
  funext M
  exact propext ⟨preserve,fun h => sp_iff.{s,r,max s u}.mpr (separates_ultra h)⟩

theorem fixed (K : ClassOf.{s,r,max s r u} L) : ℚ K = K ↔ ∃ T, K = Models T := by
  rw [generated]
  constructor
  · exact fun h => ⟨_,h.symm⟩
  rintro ⟨T,rfl⟩
  funext M
  exact propext ⟨fun h c t => h c (fun _ k => k c t),fun k _ l => l _ k⟩
end UniversalAlgebra.Horn
