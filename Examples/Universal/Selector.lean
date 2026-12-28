
import UniversalAlgebra.Universal
namespace Examples.Universal
open UniversalAlgebra.Horn
universe u

universal class Selector (X : Type u) where
  choose : X → X → X
  selects (x y : X) : choose x y = x ∨ choose x y = y

#check Selector.laws
#check Selector.models
#check Selector.roundtrip
#check Selector.universal_fixed

end Examples.Universal
