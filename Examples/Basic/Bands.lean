import UniversalAlgebra

/-!
# Bands from an ordinary typeclass

There are no hand-written product instances, signatures or axiom lists here.
`#print_theory` can inspect a class before or after deriving its theory.
-/

namespace Bands
universe u v w

-- The input can also be an existing class. Only the new subclass needs products.
class Semi (A : Type u) extends Mul A where
  assoc (x y z : A) : x * y * z = x * (y * z)

equational class Band (A : Type u) extends Semi A where
  idem (x : A) : x * x = x

/--
info: Bands.Band
mul/2
assoc  [3]  mul(mul(x0, x1), x2) = mul(x0, mul(x1, x2))
idem  [1]  mul(x0, x0) = x0
-/
#guard_msgs in
#print_theory Band

variable {A : Type u} {B : Type v} {I : Type w} {X : I → Type u}

example [Band A] [Band B] : Band (A × B) := inferInstance
example [∀ i, Band (X i)] : Band (∀ i, X i) := inferInstance
example [Band B] [∀ i, Band (X i)] : Band (B × (∀ i, X i)) := inferInstance

example [Band A] [Band B] (x : A × B) : x * x = x := Band.idem x
example [∀ i, Band (X i)] (x y : ∀ i, X i) (i : I) :
    (x * y) i = x i * y i := rfl

-- Each direction has an inverse theorem. The type on the right is a
-- model of the explicit signature Band.Sym and axiom relation Band.Law.
example (c : Band A) : Band.ofModel (Band.toModel c) = c := Band.ofModel_toModel c
example (M : UniversalAlgebra.Model Band.Law A) :
    Band.toModel (Band.ofModel M) = M := Band.toModel_ofModel M

-- A semantic axiom can be addressed by name, or used with any valuation.
example (c : Band A) (x : A) : @Mul.mul A c.toMul x x = x := by
  let M := Band.toModel c
  exact @UniversalAlgebra.Models.holds _ _ _ M.ops M.laws _ _ _ Band.Law.idem (fun _ => x)

-- No choice of a global Band instance on Bool is needed. On the same
-- carrier, the left and right projections give two different bands.
def left (A : Type u) : UniversalAlgebra.Model Band.Law A :=
  Band.toModel { mul := fun a _ => a, assoc := fun _ _ _ => rfl, idem := fun _ => rfl }

def right (A : Type u) : UniversalAlgebra.Model Band.Law A :=
  Band.toModel { mul := fun _ b => b, assoc := fun _ _ _ => rfl, idem := fun _ => rfl }

-- Their product is the rectangular band (a,b) * (c,d) = (a,d).
abbrev rectangular (A : Type u) (B : Type v) : Band (A × B) :=
  Band.ofModel ((left A).prod (right B))

example (x y : A × B) :
    letI := rectangular A B
    x * y = (x.1, y.2) := rfl

example (x y z : Bool × Bool) :
    letI := rectangular Bool Bool
    x * y * z = x * z := rfl

end Bands
