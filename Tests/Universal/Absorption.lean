import UniversalAlgebra.Universal.Hierarchy

namespace Tests.Absorption
open UniversalAlgebra.Birkhoff UniversalAlgebra.Quasi
universe u
variable {S : Nat → Type u} (K : ClassOf S)

example : 𝕌 (ℚ K) = ℚ K := universal_quasivariety K
example : ℚ (𝕌 K) = ℚ K := quasivariety_universal K
example : ℚ (𝕍 K) = 𝕍 K := quasivariety_variety K
example : 𝕍 (ℚ K) = 𝕍 K := variety_quasivariety K
example : 𝕌 (𝕍 K) = 𝕍 K := universal_variety K
example : 𝕍 (𝕌 K) = 𝕍 K := variety_universal K

end Tests.Absorption
