import UniversalAlgebra.Quasivariety

namespace Tests.Quasiequational
open UniversalAlgebra UniversalAlgebra.Quasi UniversalAlgebra.Search
universe u

class Pointed (X : Type u) where
  a : X
  b : X
  collapse (x y : X) : a = b → x = y

derive_quasiequational Pointed

def table (a b : Fin 2) : Table Pointed.Func :=
  ⟨⟨Fin 2, Free.raw ⟨fun {_} f _ => match f with
    | .a => a
    | .b => b⟩⟩, Enum.fin 2, inferInstanceAs (DecidableEq (Fin 2))⟩

#guard @decide _ (Pointed.check (table 0 1))
#guard !(@decide _ (Pointed.check (table 0 0)))

example {A : Type} (c : Pointed A) : Pointed.modelsOf (Pointed.toAlg c) :=
  Pointed.models c

quasi_class Explicit over Pointed.sig with_laws Pointed.laws
example : Explicit = Pointed.modelsOf := rfl

quasiequational class TwoPremises (A : Type u) where
  f : A → A
  joint (x y : A) : f x = f y → f (f x) = y → x = y

example : (TwoPremises.laws.map fun c => c.premises.length) = [2] := rfl
example {A : Type (u+1)} (c : TwoPremises A) :
    TwoPremises.ofAlg (TwoPremises.toAlg c) (TwoPremises.models c) = c :=
  TwoPremises.roundtrip c

quasiequational class NoOps (X : Type u) where
  refl (x : X) : x = x

example : NoOps.modelsOf (NoOps.toAlg (⟨fun _ => rfl⟩ : NoOps Empty)) :=
  NoOps.models _

quasiequational class NoLaws (X : Type u) where
  op : X → X
example : NoLaws.laws = [] := rfl

class WithRelation (X : Type u) where
  rel : X → X → Prop

/-- error: quasiequational classes cannot declare relations. Use horn class -/
#guard_msgs in
derive_quasiequational WithRelation

class Denial (X : Type u) where
  forbid (x : X) : x = x → False

/-- error: Tests.Quasiequational.Denial.forbid must conclude an equation. Use horn class for denials -/
#guard_msgs in
derive_quasiequational Denial

end Tests.Quasiequational
