import UniversalAlgebra.Logic.Deduction
import UniversalAlgebra.Congruence.Quotient
import UniversalAlgebra.Morphism.Category

/-!
# Free algebras on an arbitrary type of generators

The raw term algebra need not satisfy the theory. We first form its quotient
in the empty theory of the same signature. The proof system supplies both
a congruence on terms and the proof that the quotient satisfies all axioms.
-/

namespace UniversalAlgebra
universe s u v
variable {S : Nat → Type s} {T : Theory S} {X : Type u} {A : Type v}

namespace Free

/-- The signature alone, with no identities assumed. -/
def noLaws (S : Nat → Type s) : Theory S := fun _ _ _ => False

/-- View an interpretation as a model of the empty theory. -/
def raw (ops : Ops S A) : Model (noLaws S) A :=
  ⟨ops, ⟨fun {_ _ _} h => False.elim h⟩⟩

/-- Derivability is a congruence on the absolutely free term algebra. -/
def congruence (T : Theory S) (X : Type u) :
    Congruence (raw (inferInstance : Ops S (TermOn S X))) where
  r := Derives T
  iseqv := ⟨Derives.refl, Derives.symm, Derives.trans⟩
  compatible f _ _ h := Derives.congr f h

end Free

/-- Terms on `X` modulo provable equality in `T`. -/
abbrev Free (T : Theory S) (X : Type u) : Type (max s u) :=
  (Free.congruence T X).Quotient

namespace Free

/-- The equivalence class of a term. -/
def ofTerm (T : Theory S) (t : TermOn S X) : Free T X :=
  (congruence T X).mkQ t

theorem ofTerm_surjective (T : Theory S) (q : Free T X) :
    ∃ t, ofTerm T t = q := (congruence T X).mkQ_surjective q

theorem ofTerm_eq (T : Theory S) {l r : TermOn S X} :
    ofTerm T l = ofTerm T r ↔ Derives T l r :=
  (congruence T X).mkQ_eq_mkQ

/-- Every valuation of the variables of one axiom lifts to a finite tuple
of terms. Its two instances have equal classes by the axiom rule. -/
def model (T : Theory S) (X : Type u) : Model T (Free T X) where
  ops := (congruence T X).quotientModel.ops
  laws := by
    let q := (congruence T X).mkQ
    refine @Models.mk S T _ (congruence T X).quotientModel.ops ?_
    intro n l r e ρ
    obtain ⟨σ, rfl⟩ := liftTuple q (congruence T X).mkQ_surjective ρ
    rw [← q.map_term σ l, ← q.map_term σ r]
    exact (ofTerm_eq T).mpr (Derives.axiom_ e σ)

/-- The generator map is defined without any claim of injectivity.
For instance, a theory may identify every pair of elements. -/
def gen (T : Theory S) (x : X) : Free T X := ofTerm T (.var x)

theorem ofTerm_app (T : Theory S) {n : Nat} (f : S n) (ts : Fin n → TermOn S X) :
    ofTerm T (.app f ts) = @Ops.act S _ (model T X).ops n f (ofTerm T ∘ ts) :=
  (congruence T X).mkQ.map_op f ts

/-- To prove a property on a free algebra it suffices to establish it on
generators and to show that the basic operations preserve it. -/
theorem induction {P : Free T X → Prop}
    (hv : ∀ x, P (gen T x))
    (ha : ∀ {n} (f : S n) (xs : Fin n → Free T X), (∀ i, P (xs i)) →
      P (@Ops.act S _ (model T X).ops n f xs))
    (q : Free T X) : P q := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective T q
  induction t with
  | var x => exact hv x
  | app f ts ih =>
    rw [ofTerm_app]
    exact ha f _ ih

/-- Evaluation at the generators gives the quotient projection. -/
@[simp] theorem eval_gen (T : Theory S) (t : TermOn S X) :
    @TermOn.eval S X _ (model T X).ops (gen T) t = ofTerm T t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact (congrArg (@Ops.act S _ (model T X).ops _ f) (funext ih)).trans
      (ofTerm_app T f ts).symm

private def interpret (a : Model T A) (ρ : X → A) :
    Hom (raw (inferInstance : Ops S (TermOn S X))) (raw a.ops) :=
  ⟨@TermOn.eval S X A a.ops ρ, fun {_} _ _ => rfl⟩

/-- Extend an assignment on generators by evaluating representatives.
Soundness makes this independent of the representative. -/
def lift (a : Model T A) (ρ : X → A) : Hom (model T X) a :=
  let h := (congruence T X).lift (interpret a ρ)
    (fun ⦃_ _⦄ d => Derives.sound d a ρ)
  ⟨h.toFun, h.map_op⟩

@[simp] theorem lift_ofTerm (a : Model T A) (ρ : X → A) (t : TermOn S X) :
    lift a ρ (ofTerm T t) = @TermOn.eval S X A a.ops ρ t := rfl

@[simp] theorem lift_gen (a : Model T A) (ρ : X → A) (x : X) :
    lift a ρ (gen T x) = ρ x := rfl

theorem hom_ofTerm {a : Model T A} (f : Hom (model T X) a) (t : TermOn S X) :
    f (ofTerm T t) = @TermOn.eval S X A a.ops (f.toFun ∘ gen T) t := by
  rw [← eval_gen T t]
  letI := (model T X).ops
  letI := a.ops
  exact TermOn.map_eval f.toFun f.map_op (gen T) t

/-- Maps out of a free algebra are determined by their values on generators. -/
theorem hom_ext {a : Model T A} {f g : Hom (model T X) a}
    (h : ∀ x, f (gen T x) = g (gen T x)) : f = g := by
  apply Hom.ext
  intro q
  obtain ⟨t, rfl⟩ := ofTerm_surjective T q
  rw [hom_ofTerm, hom_ofTerm]
  exact congrArg (fun ρ => @TermOn.eval S X A a.ops ρ t) (funext h)

theorem lift_unique (a : Model T A) (ρ : X → A) (f : Hom (model T X) a)
    (h : ∀ x, f (gen T x) = ρ x) : f = lift a ρ := hom_ext h

/-- In a theory with a model containing two distinct elements, generators
can be separated by two-valued assignments. Decidable equality on X makes
the assignment constructive. -/
theorem gen_injective [DecidableEq X] (a : Model T A) {p q : A} (hne : p ≠ q)
    ⦃x y : X⦄ (h : gen T x = gen T y) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have e := congrArg (lift a (fun z => if x = z then p else q)).toFun h
    simp [hxy] at e
    exact False.elim (hne e)

end Free
end UniversalAlgebra
