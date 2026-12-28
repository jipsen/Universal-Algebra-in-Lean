import Examples.Free.FreeBands
import Tests.Basic.Products

/-! Regression tests for deduction, free objects and changes of universe. -/

namespace Tests.Free
open UniversalAlgebra
open Bands
universe u v w
variable {X : Type u} {Y : Type v} {A : Type w}

-- Nullary operations generate genuine elements on an empty generator type.
example : Pointed.Free Empty := Pointed.unit
example : Pointed.Free.ofTerm (X := Empty) Pointed.Term.unit = Pointed.unit :=
  Pointed.Free.ofTerm_unit

-- The law fixes does not need variables. The generated unary rule can use it.
example : Involutive.Derives (X := Empty)
    (Involutive.Term.star (Involutive.Term.star Involutive.Term.e))
    (Involutive.Term.star Involutive.Term.e) :=
  Involutive.Derives.congr_star Involutive.Derives.fixes

example (x y : Malcev.Term X) :
    Malcev.Derives (Malcev.Term.p x x y) y := Malcev.Derives.l x y

example (x y : Malcev.Term X) :
    Malcev.Derives (Malcev.Term.p x (Malcev.Term.p x y y) y) y :=
  (Malcev.Derives.congr_p (.refl _) (Malcev.Derives.r x y) (.refl _)).trans
    (Malcev.Derives.l x y)

-- In a trivial variety distinct generators may coincide.
example : AtMostOne.Free.gen false = AtMostOne.Free.gen true :=
  AtMostOne.Free.ofTerm_eq.mpr (AtMostOne.Derives.only (.var false) (.var true))

example : Band.Free.gen false ≠ Band.Free.gen true := by
  intro h
  letI := Band.ofModel (left Bool)
  have e : false = true := Band.Free.gen_injective (by decide : false ≠ true) h
  cases e

example {p q : Band.Term X} :
    Band.Free.ofTerm p = Band.Free.ofTerm q ↔ Band.Entails p q :=
  Band.Free.ofTerm_eq_iff_entails

example (p : Band.Term X) :
    Band.evalTerm Band.Free.gen p = Band.Free.ofTerm p := Band.Free.eval_gen p

example (x : X) (f : X → Y) :
    Band.Free.map f (Band.Free.gen x) = Band.Free.gen (f x) := by simp

example [Band A] (ρ : X → A) (p : Band.Term X) :
    Band.Free.lift ρ (Band.Free.ofTerm p) = Band.evalTerm ρ p := by simp

example {p q : Band.Term X} (h : Band.Entails p q) [Band A] (ρ : X → A) :
    Band.evalTerm ρ p = Band.evalTerm ρ q := Band.sound (Band.complete h) ρ

example {p q : Band.Term X} (d : Band.Derives p q) (σ : X → Band.Term Y) :
    Band.Derives (p.subst σ) (q.subst σ) := d.subst σ

example (p : Band.Term X) (σ : X → Band.Term Y) :
    Band.Free.ofTerm (p.subst σ) =
      Band.Free.lift (Band.Free.ofTerm ∘ σ) (Band.Free.ofTerm p) :=
  Band.Free.ofTerm_subst σ p

example {p q : Band.Term X} (h : Band.Entails p q) :
    ∃ L : List (Theory.Axiom Band.Law), Entails (Theory.fromList Band.Law L) p q :=
  Entails.compact (Derives.entails (Band.complete h))

example {T U : Theory Band.Sym} (e : T.closure = U.closure)
    {p q : Band.Term X} (d : Derives T p q) : Derives U p q :=
  d.cut (fun ⦃_ _ _⦄ h => e ▸ Theory.extensive T h)

example (a : Model Band.Law A) (f : Hom (UniversalAlgebra.Free.model Band.Law Empty) a) :
    f = UniversalAlgebra.Free.initialMap a := UniversalAlgebra.Free.initial_unique a f

-- An actual infinite theory and an equation using a single axiom.
def allPairs : Theory Magma.Sym := fun _ _ _ => True

example (u v : Magma.Term Nat) :
    ∃ L : List (Theory.Axiom allPairs), Derives (Theory.fromList allPairs L) u v := by
  have d : Derives allPairs u v :=
    .axiom_ (l := Term.var (0 : Fin 2)) (r := Term.var (1 : Fin 2))
      trivial (cons u (cons v nil))
  exact d.finite_support

example {X : Type u} (q : AtMostOne.Free X) :
    ∃ x : X, AtMostOne.Free.gen x = q := by
  induction q using AtMostOne.Free.induction with
  | hgen x => exact ⟨x, rfl⟩

example (q : Pointed.Free Empty) : q = Pointed.unit := by
  induction q using Pointed.Free.induction with
  | hgen x => exact nomatch x
  | h_unit => rfl

example (q : Involutive.Free Empty) : q = UnitBand.e := by
  induction q using Involutive.Free.induction with
  | hgen x => exact nomatch x
  | h_e => rfl
  | h_op x y hx hy => rw [hx, hy, UnitBand.left]
  | h_star x hx => rw [hx, Involutive.fixes]

example {X : Type u} (P : Malcev.Free X → Prop)
    (hv : ∀ x, P (Malcev.Free.gen x))
    (hm : ∀ x y z, P x → P y → P z → P (Malcev.p x y z))
    (q : Malcev.Free X) : P q := by
  induction q using Malcev.Free.induction with
  | hgen x => exact hv x
  | h_p x y z hx hy hz => exact hm x y z hx hy hz

end Tests.Free
