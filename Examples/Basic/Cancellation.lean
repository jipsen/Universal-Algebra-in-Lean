import UniversalAlgebra.Quasivariety

namespace Examples.Cancellation
universe u

quasiequational class LeftCancellativeSemigroup (A : Type u) extends Mul A where
  assoc (x y z : A) : x * y * z = x * (y * z)
  cancel (x y z : A) : x * y = x * z → y = z

open UniversalAlgebra.Quasi

example {A : Type u} (c : LeftCancellativeSemigroup A) :
    LeftCancellativeSemigroup.ofAlg (LeftCancellativeSemigroup.toAlg c)
      (LeftCancellativeSemigroup.models c) = c :=
  LeftCancellativeSemigroup.roundtrip c

example : ℚ LeftCancellativeSemigroup.modelsOf = LeftCancellativeSemigroup.modelsOf :=
  LeftCancellativeSemigroup.axiomatized

end Examples.Cancellation
