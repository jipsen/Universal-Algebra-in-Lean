import UniversalAlgebra

/-! Regression tests for arities, implicit arguments, inheritance and universes. -/

namespace Tests
universe u v w

equational class Magma (A : Type u) where
  op : A → A → A

equational class UnitBand (A : Type u) extends Magma A where
  e : A
  idempotent {x : A} : op x x = x
  assoc (x y z : A) : op (op x y) z = op x (op y z)
  left (x : A) : op e x = x
  right (x : A) : op x e = x

equational class Involutive (A : Type u) extends UnitBand A where
  star : A → A
  invol (x : A) : star (star x) = x
  reverse (x y : A) : star (op x y) = op (star y) (star x)
  fixes : star e = e

equational class Malcev (A : Type u) where
  p : A → A → A → A
  l {x y : A} : p x x y = y
  r (x y : A) : p x y y = x

equational class Pointed (A : Type u) where
  unit : A

-- Laws without symbols and symbols without laws both have empty eliminators.
equational class AtMostOne (A : Type u) where
  only (x y : A) : x = y

variable {A : Type u} {B : Type v} {I : Type w} {X : I → Type u}

example [Involutive A] [Involutive B] :
    (UnitBand.e : A × B) = (UnitBand.e, UnitBand.e) := rfl

example [∀ i, Involutive (X i)] [Involutive B] :
    Involutive (B × (∀ i, X i)) := inferInstance

example [∀ i, Involutive (X i)] (x y : ∀ i, X i) (i : I) :
    Involutive.star (Magma.op x y) i =
      Involutive.star (Magma.op (x i) (y i)) := rfl

example [Malcev A] [Malcev B] (x y : A × B) :
    Malcev.p x x y = y := Malcev.l

example [Malcev A] (x y : Nat → A) :
    Malcev.p x y y = x := Malcev.r x y

example [∀ i, AtMostOne (X i)] (x y : ∀ i, X i) : x = y :=
  AtMostOne.only x y

example (X : Empty → Type u) : Involutive (∀ i, X i) := by
  letI : ∀ i, Involutive (X i) := fun i => nomatch i
  exact inferInstance

-- The product on formal models is exactly the transported class product.
example (a : Involutive A) (b : Involutive B) :
    Involutive.toModel (@Involutive.instProd A B a b) =
      (Involutive.toModel a).prod (Involutive.toModel b) :=
  Involutive.toModel_ofModel _

example (x : ∀ i, Involutive (X i)) :
    Involutive.toModel (@Involutive.instPi I X x) =
      UniversalAlgebra.Model.pi (fun i => Involutive.toModel (x i)) :=
  Involutive.toModel_ofModel _

-- Check the representation maps are also executable on a concrete carrier.
def boolPoint : UniversalAlgebra.Model Pointed.Law Bool :=
  Pointed.toModel { unit := true }

#guard (@Pointed.unit _ (Pointed.ofModel (boolPoint.prod boolPoint))) == (true, true)

class Plain (A : Type u) where
  f : A → A
  invol (x : A) : f (f x) = x

namespace Nested
derive_theory Plain
end Nested

example : UniversalAlgebra.Representation Plain.{u} Plain.Law := Plain.representation

run_cmd do
  if (← Lean.getEnv).contains (``Plain ++ `instProd) then
    throwError "derive_theory should not generate product instances"

end Tests
