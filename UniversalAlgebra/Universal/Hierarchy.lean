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

theorem uq (K : ClassOf S) : 𝕌 (Quasi.ℚ K) = Quasi.ℚ K := by
  funext A
  exact propext ⟨fun h => (congrFun (q_idem K) A).mp (u_le_q h),u_ext⟩
theorem qu (K : ClassOf S) : Quasi.ℚ (𝕌 K) = Quasi.ℚ K := by
  funext A
  exact propext ⟨fun h => (congrFun (q_idem K) A).mp (q_mono (fun _ => u_le_q) h),
    q_mono (fun _ => u_ext)⟩
theorem qv (K : ClassOf S) : Quasi.ℚ (𝕍 K) = 𝕍 K := by
  funext A
  exact propext ⟨fun h => (congrFun (idempotent K) A).mp (Quasi.quasi_le_variety _ h),q_ext⟩
theorem vq (K : ClassOf S) : 𝕍 (Quasi.ℚ K) = 𝕍 K := by
  funext A
  exact propext ⟨least (stable_hsp K) (fun _ => Quasi.quasi_le_variety K),
    monotone (fun _ => q_ext)⟩
theorem uv (K : ClassOf S) : 𝕌 (𝕍 K) = 𝕍 K := by
  funext A
  exact propext ⟨fun h => (congrFun (qv K) A).mp (u_le_q h),u_ext⟩
theorem vu (K : ClassOf S) : 𝕍 (𝕌 K) = 𝕍 K := by
  funext A
  exact propext ⟨least (stable_hsp K) (fun _ h => Quasi.quasi_le_variety K (u_le_q h)),
    monotone (fun _ => u_ext)⟩
end UniversalAlgebra.Birkhoff
