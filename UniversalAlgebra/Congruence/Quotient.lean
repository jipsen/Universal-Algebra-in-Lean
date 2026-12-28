import UniversalAlgebra.Morphism.Hom
import UniversalAlgebra.Basic.Closure

/-!
# Congruences and quotient algebras

A congruence is a setoid respected by all basic operations. Its quotient
operations are computable, including nullary symbols and arbitrary finite
arities. The projection is a surjective homomorphism. A homomorphism
constant on each class factors uniquely through the projection.
-/

namespace UniversalAlgebra
universe s u v
variable {A : Type u} {B : Type v}

namespace Tuple
variable (s : Setoid A) {n : Nat}

private theorem related {x y : A} {a b : Fin n → A} (h : s.r x y)
    (k : ∀ i, s.r (a i) (b i)) (j : Fin (n+1)) :
    s.r (Fin.cases x a j) (Fin.cases y b j) := by
  cases j using Fin.cases with
  | zero => exact h
  | succ i => exact k i

private def Invariant (f : (Fin n → A) → B) : Prop :=
  ∀ x y, (∀ i, s.r (x i) (y i)) → f x = f y

private def fixHead (f : (Fin (n+1) → A) → B) (h : Invariant s f)
    (q : Quotient s) (a : Fin n → A) : B :=
  Quotient.lift (fun x => f (Fin.cases x a))
    (fun _ _ r => h _ _ (related s r (fun i => s.iseqv.refl (a i)))) q

private theorem invariant_fixHead (f : (Fin (n+1) → A) → B) (h : Invariant s f)
    (q : Quotient s) : Invariant s (fixHead s f h q) := by
  induction q using Quotient.ind with
  | _ x => exact fun _ _ k => h _ _ (related s (s.iseqv.refl x) k)

-- Lift one argument at a time. No choice of representatives is required.
private def descend {m : Nat} (f : (Fin m → A) → B) (h : Invariant s f)
    (x : Fin m → Quotient s) : B :=
  match m with
  | 0 => f Fin.elim0
  | _+1 => descend (fixHead s f h (x 0)) (invariant_fixHead s f h (x 0)) (fun i => x i.succ)

private theorem descend_mk (f : (Fin n → A) → B) (h : Invariant s f) (x : Fin n → A) :
    descend s f h (Quotient.mk s ∘ x) = f x := by
  induction n with
  | zero =>
    exact congrArg f (funext fun i => nomatch i)
  | succ n ih =>
    simp only [descend]
    exact (ih _ _ (fun j => x j.succ)).trans (congrArg f (by
      funext i
      cases i using Fin.cases <;> rfl))

end Tuple

variable {S : Nat → Type s} {T : Theory S} {a : Model T A} {b : Model T B}

/-- An equivalence relation compatible with every operation on this model. -/
structure Congruence (a : Model T A) extends Setoid A where
  compatible : ∀ {n} (f : S n) (x y : Fin n → A), (∀ i, r (x i) (y i)) →
    r (@Ops.act S A a.ops n f x) (@Ops.act S A a.ops n f y)

/-- Every homomorphism determines a congruence on its source. -/
def Hom.ker (f : Hom a b) : Congruence a where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  compatible op x y h := (f.map_op op x).trans
    ((congrArg (@Ops.act S B b.ops _ op) (funext h)).trans (f.map_op op y).symm)

namespace Congruence

theorem ext {θ φ : Congruence a} (h : ∀ x y, θ.r x y ↔ φ.r x y) : θ = φ := by
  cases θ with | mk p hp =>
  cases φ with | mk q hq =>
  have he : p = q := by
    cases p
    cases q
    congr
    funext x y
    exact propext (h x y)
  cases he
  rfl

/-- The smallest congruence. -/
def diag (a : Model T A) : Congruence a := (Hom.id a).ker

/-- The largest congruence. -/
def total (a : Model T A) : Congruence a where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  compatible _ _ _ _ := trivial

/-- An arbitrary intersection of congruences, including the empty family. -/
def intersection (a : Model T A) (P : Congruence a → Prop) : Congruence a where
  r x y := ∀ θ, P θ → θ.r x y
  iseqv := {
    refl := fun x θ _ => θ.iseqv.refl x
    symm := fun h θ p => θ.iseqv.symm (h θ p)
    trans := fun h k θ p => θ.iseqv.trans (h θ p) (k θ p) }
  compatible op x y h θ p := θ.compatible op x y (fun i => h i θ p)

/-- The least congruence containing an arbitrary binary relation. -/
def generated (a : Model T A) (R : A → A → Prop) : Congruence a :=
  intersection a (fun θ => ∀ ⦃x y⦄, R x y → θ.r x y)

theorem subset_generated (a : Model T A) (R : A → A → Prop) ⦃x y⦄ (h : R x y) :
    (generated a R).r x y := fun _ hr => hr h

theorem generated_le_iff (R : A → A → Prop) (φ : Congruence a) :
    (∀ ⦃x y⦄, (generated a R).r x y → φ.r x y) ↔ (∀ ⦃x y⦄, R x y → φ.r x y) :=
  ⟨fun h ⦃_ _⦄ hr => h (subset_generated a R hr), fun hr ⦃_ _⦄ h => h φ hr⟩

variable (θ : Congruence a)

/-- Congruences respect all term operations. -/
theorem compatible_term {m : Nat} (t : Term S m) (x y : Fin m → A)
    (h : ∀ i, θ.r (x i) (y i)) :
    θ.r (@eval S m A a.ops x t) (@eval S m A a.ops y t) := by
  induction t with
  | var i => exact h i
  | app f ts ih => exact θ.compatible f _ _ ih

/-- The carrier of the quotient, using Lean's setoid quotient. -/
abbrev Quotient := _root_.Quotient θ.toSetoid

private abbrev proj := _root_.Quotient.mk θ.toSetoid

private theorem invariant (op : S n) :
    Tuple.Invariant θ.toSetoid (θ.proj ∘ @Ops.act S A a.ops n op) :=
  fun x y h => _root_.Quotient.sound (θ.compatible op x y h)

/-- Interpret each symbol on equivalence classes by finite quotient lifting. -/
abbrev quotientOps : Ops S θ.Quotient where
  act op := Tuple.descend θ.toSetoid _ (θ.invariant op)

private theorem preserves_proj : @Preserves A θ.Quotient S a.ops θ.quotientOps θ.proj :=
  fun {_} op x => (Tuple.descend_mk θ.toSetoid _ (θ.invariant op) x).symm

/-- The quotient satisfies every identity of the original algebra. -/
def quotientModel : Model T θ.Quotient :=
  a.image θ.quotientOps θ.proj θ.preserves_proj _root_.Quotient.exists_rep

/-- Canonical projection onto the quotient. -/
def mkQ : Hom a θ.quotientModel := ⟨θ.proj, θ.preserves_proj⟩

theorem mkQ_surjective (q : θ.Quotient) : ∃ x, θ.mkQ x = q :=
  _root_.Quotient.exists_rep q

theorem mkQ_eq_mkQ {x y : A} : θ.mkQ x = θ.mkQ y ↔ θ.r x y :=
  ⟨_root_.Quotient.exact, _root_.Quotient.sound⟩

@[simp] theorem ker_mkQ : θ.mkQ.ker = θ :=
  ext fun _ _ => θ.mkQ_eq_mkQ

variable (f : Hom a b) (h : ∀ ⦃x y⦄, θ.r x y → f x = f y)

/-- Descend a homomorphism constant on the classes of θ. -/
def lift (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) : Hom θ.quotientModel b where
  toFun := _root_.Quotient.lift f (fun _ _ r => h r)
  map_op := by
    intro n op ys
    obtain ⟨xs, rfl⟩ := liftTuple θ.mkQ θ.mkQ_surjective ys
    rw [← θ.mkQ.map_op op xs]
    exact f.map_op op xs

@[simp] theorem lift_mkQ (x : A) : θ.lift f h (θ.mkQ x) = f x := rfl

@[simp] theorem lift_comp_mkQ : (θ.lift f h).comp θ.mkQ = f :=
  Hom.ext (fun _ => rfl)

/-- The projection is epic. -/
theorem cancel_mkQ {g k : Hom θ.quotientModel b} (e : g.comp θ.mkQ = k.comp θ.mkQ) :
    g = k := by
  apply Hom.ext
  intro q
  obtain ⟨x, rfl⟩ := θ.mkQ_surjective q
  exact congrArg (fun l : Hom a b => l x) e

theorem lift_unique (g : Hom θ.quotientModel b) (e : g.comp θ.mkQ = f) : g = θ.lift f h :=
  θ.cancel_mkQ (e.trans (θ.lift_comp_mkQ f h).symm)

end Congruence

namespace Hom

variable (f : Hom a b)

/-- The map induced by a homomorphism on its kernel quotient. -/
def factor : Hom f.ker.quotientModel b := f.ker.lift f (fun ⦃_ _⦄ h => h)

@[simp] theorem factor_mkQ (x : A) : f.factor (f.ker.mkQ x) = f x := rfl

theorem factor_injective ⦃x y⦄ (h : f.factor x = f.factor y) : x = y := by
  obtain ⟨x, rfl⟩ := f.ker.mkQ_surjective x
  obtain ⟨y, rfl⟩ := f.ker.mkQ_surjective y
  exact f.ker.mkQ_eq_mkQ.mpr h

theorem factor_surjective (onto : ∀ y, ∃ x, f x = y) (y : B) : ∃ q, f.factor q = y := by
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨f.ker.mkQ x, rfl⟩

end Hom
end UniversalAlgebra
