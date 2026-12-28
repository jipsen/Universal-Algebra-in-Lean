import UniversalAlgebra.Universal.Representation
import UniversalAlgebra.Malcev.FiniteJonsson

namespace UniversalAlgebra.Horn.UC
universe s r u
variable {L : Signature.{s,r}} {K : ClassOf.{s,r,max s r u} L}

theorem le_horn {A} (h : 𝕌 K A) : (universalLaws K).Models A := by
  rw [generated] at h
  exact ⟨fun c t => (positive_iff c).mp (h _ (fun _ k => (positive_iff c).mpr (t _ k))),
    fun d t => (denial_iff d).mp (h _ (fun _ k => (denial_iff d).mpr (t _ k)))⟩

theorem le_quasi {A} (h : 𝕌 K A) : ℚ K A := by
  rw [Horn.generated]
  exact (le_horn h).1
end UniversalAlgebra.Horn.UC

namespace UniversalAlgebra.Birkhoff
universe u
variable {S : Nat → Type u} {K : ClassOf S} {A : Alg S}
def 𝕌 (K : ClassOf S) := 𝕊 (ℙᵤ K)

def mixed (K : ClassOf S) : Horn.ClassOf.{u,0,u} (Horn.algebraic S) := fun B => K B.alg

theorem universal_iff : 𝕌 K A ↔ Horn.𝕌 (mixed K) (Horn.ofAlgebra A) := by
  constructor
  · rintro ⟨_,⟨I,B,U,k,rfl⟩,f,e⟩
    refine ⟨_,⟨I,fun i => Horn.ofAlgebra (B i),U,k,rfl⟩,⟨f,?_⟩,e,?_⟩ <;>
      intro n p <;> cases p
  · rintro ⟨_,⟨I,B,U,k,rfl⟩,f,e⟩
    exact ⟨_,⟨I,fun i => (B i).alg,U,k,rfl⟩,f.toHom,e.1⟩

theorem u_ext (h : K A) : 𝕌 K A :=
  universal_iff.mpr (Horn.UC.extensive.{u,0,u} (K := mixed K) h)

theorem u_le_q (h : 𝕌 K A) : Quasi.ℚ K A := by
  obtain ⟨B,b,f,e⟩ := h
  apply sub_product_iff.mpr
  exact fun _ _ ne => ⟨B,b,f,fun z => ne (e z)⟩

theorem finite_universal (fin : FiniteGenerators K) : 𝕌 K = 𝕊 K := by
  funext A
  apply propext
  constructor
  · rintro ⟨_,⟨I,B,U,k,rfl⟩,f,e⟩
    obtain ⟨D,t,g,l⟩ := finite_ultra fin U k
    exact ⟨D,t,g.comp f,fun _ _ h => e (l h)⟩
  · rintro ⟨D,k,f,e⟩
    obtain ⟨B,b,g,l⟩ := u_ext k
    exact ⟨B,b,g.comp f,fun _ _ h => e (l h)⟩

theorem u_idem (K : ClassOf S) : 𝕌 (𝕌 K) = 𝕌 K := by
  funext A
  apply propext
  refine ⟨?_,u_ext⟩
  intro h
  apply universal_iff.mpr
  rw [← Horn.UC.idempotent.{u,0,u} (mixed K)]
  apply Horn.UC.monotone.{u,0,u} _ (universal_iff.mp h)
  intro B b
  have p := universal_iff.mp (show 𝕌 K B.alg from b)
  have eq : Horn.ofAlgebra B.alg = B := by
    cases B with
    | mk a rel =>
      have z : @(Horn.ofAlgebra a).rel = @rel := by funext n p; cases p
      cases z
      rfl
  rwa [← eq]

private theorem q_ext (h : K A) : Quasi.ℚ K A := u_le_q (u_ext h)
private theorem q_mono {J : ClassOf S} (i : ∀ B, K B → J B) (h : Quasi.ℚ K A) :
    Quasi.ℚ J A := by
  rw [Quasi.generated] at h ⊢
  exact fun c l => h c fun B b => l B (i B b)
private theorem q_idem (K : ClassOf S) : Quasi.ℚ (Quasi.ℚ K) = Quasi.ℚ K :=
  (Quasi.fixed _).mpr ⟨_,Quasi.generated K⟩

def universalClosure (S : Nat → Type u) : PredicateClosure (Alg S) where
  cl := 𝕌
  extensive := u_ext
  monotone := by
    rintro K J inc A ⟨B,⟨I,F,U,k,rfl⟩,f,e⟩
    exact ⟨_,⟨I,F,U,fun i => inc _ (k i),rfl⟩,f,e⟩
  idempotent := u_idem

def quasivarietyClosure (S : Nat → Type u) : PredicateClosure (Alg S) :=
  ⟨Quasi.ℚ, q_ext, fun h => q_mono h, q_idem⟩

def varietyClosure (S : Nat → Type u) : PredicateClosure (Alg S) :=
  ⟨𝕍, extensive, fun h => monotone h, idempotent⟩

theorem universal_quasivariety (K : ClassOf S) : 𝕌 (Quasi.ℚ K) = Quasi.ℚ K :=
  ((universalClosure S).absorb (quasivarietyClosure S)
    (fun _ _ h => u_le_q h) K).1

theorem quasivariety_universal (K : ClassOf S) : Quasi.ℚ (𝕌 K) = Quasi.ℚ K :=
  ((universalClosure S).absorb (quasivarietyClosure S)
    (fun _ _ h => u_le_q h) K).2

theorem quasivariety_variety (K : ClassOf S) : Quasi.ℚ (𝕍 K) = 𝕍 K :=
  ((quasivarietyClosure S).absorb (varietyClosure S)
    (fun _ _ h => Quasi.quasi_le_variety _ h) K).1

theorem variety_quasivariety (K : ClassOf S) : 𝕍 (Quasi.ℚ K) = 𝕍 K :=
  ((quasivarietyClosure S).absorb (varietyClosure S)
    (fun _ _ h => Quasi.quasi_le_variety _ h) K).2

theorem universal_variety (K : ClassOf S) : 𝕌 (𝕍 K) = 𝕍 K :=
  ((universalClosure S).absorb (varietyClosure S)
    (fun _ _ h => Quasi.quasi_le_variety _ (u_le_q h)) K).1

theorem variety_universal (K : ClassOf S) : 𝕍 (𝕌 K) = 𝕍 K :=
  ((universalClosure S).absorb (varietyClosure S)
    (fun _ _ h => Quasi.quasi_le_variety _ (u_le_q h)) K).2

end UniversalAlgebra.Birkhoff
