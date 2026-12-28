import UniversalAlgebra.Malcev.TermConditions
import UniversalAlgebra.Relative.RelativeSI

namespace UniversalAlgebra.Quasi
open Birkhoff CompleteOrder
universe u
variable {S : Nat → Type u} {T : Clause S → Prop} {A : Alg S}

def RD (T : Clause S → Prop) (A : Alg S) :=
  ∀ a b c : Rel T A, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)
def RelativelyCongruenceDistributive (T : Clause S → Prop) := ∀ A, ModelsOf T A → RD T A

namespace Rel
def Prime (d : Rel T A) := ∀ b c : Rel T A, b ⊓ c ≤ d → b ≤ d ∨ c ≤ d
private theorem ml (a b : Rel T A) : a ⊓ b ≤ a := (le_meet.mp (refl _)).1
private theorem mr (a b : Rel T A) : a ⊓ b ≤ b := (le_meet.mp (refl _)).2
private theorem jl (a b : Rel T A) : a ≤ a ⊔ b := (join_le.mp (refl _)).1
private theorem jr (a b : Rel T A) : b ≤ a ⊔ b := (join_le.mp (refl _)).2

theorem cmi_prime (h : RD T A) (d : Rel T A) (k : d.CMI) : d.Prime := by
  intro b c e
  have t : (d ⊔ b) ⊓ (d ⊔ c) ≤ d := by
    apply trans (h _ _ _)
    apply join_le.mpr
    refine ⟨mr _ _,?_⟩
    apply trans (le_meet.mpr ⟨mr _ _,ml _ _⟩ : (d ⊔ b) ⊓ c ≤ c ⊓ (d ⊔ b))
    exact trans (h _ _ _) (join_le.mpr ⟨mr _ _,trans (le_meet.mpr ⟨mr _ _,ml _ _⟩) e⟩)
  have eq := antisymm t (le_meet.mpr ⟨jl _ _,jl _ _⟩)
  have a : d = d ⊔ b ∨ d = d ⊔ c := k (fun z => z = d ⊔ b ∨ z = d ⊔ c) eq
  rcases a with g|g
  · exact .inl (show b ≤ d from Eq.mpr (congrArg (fun z => b ≤ z) g) (jr _ _))
  · exact .inr (show c ≤ d from Eq.mpr (congrArg (fun z => c ≤ z) g) (jr _ _))

theorem rd_iff : RD T A ↔ ∀ d : Rel T A, d.CMI → d.Prime := by
  refine ⟨cmi_prime,?_⟩
  intro h a b c
  let z := (a ⊓ b) ⊔ (a ⊓ c)
  change a ⊓ (b ⊔ c) ≤ z
  rw [← meet_cmi z]
  apply greatest
  rintro d ⟨k,g⟩
  obtain ⟨l,r⟩ := join_le.mp k
  rcases h d g a b l with p|p
  · exact trans (ml _ _) p
  rcases h d g a c r with q|q
  · exact trans (ml _ _) q
  exact trans (mr _ _) (join_le.mpr ⟨p,q⟩)

theorem prime_finite {d : Rel T A} (p : d.Prime) (L : List (Rel T A))
    (n : ¬ (⊤ : Rel T A) ≤ d) (k : infimum (fun b => b ∈ L) ≤ d) :
    ∃ b ∈ L, b ≤ d := by
  induction L with
  | nil => exact False.elim (n (trans (greatest (by simp)) k))
  | cons a L ih =>
    have e : a ⊓ infimum (fun b => b ∈ L) ≤ infimum (fun b => b ∈ a::L) := by
      apply greatest
      intro b hb
      rcases List.mem_cons.mp hb with rfl|t
      · exact ml _ _
      · exact trans (mr _ _) (lower t)
    rcases p _ _ (trans e k) with t|t
    · exact ⟨a,by simp,t⟩
    obtain ⟨b,hb,g⟩ := ih t
    exact ⟨b,by simp [hb],g⟩
end Rel

theorem rcd_iff : RelativelyCongruenceDistributive T ↔ ∀ A, ModelsOf T A → ∀ d : Rel T A, d.CMI → d.Prime :=
  ⟨fun h A a => Rel.rd_iff.mp (h A a),fun h A a => Rel.rd_iff.mpr (h A a)⟩

theorem rsi_prime (h : RelativelyCongruenceDistributive T) (a : ModelsOf T A) (r : RelativelySubdirectlyIrreducible T A) :
    (⊥ : Rel T A).Prime := (rcd_iff.mp h) A a _ r

namespace Rel
/-- Least relative congruence above an ordinary congruence. -/
def radical (T : Clause S → Prop) (A : Alg S) (d : Congruence A.model) :=
  gen T A d.r

theorem radical_le {d : Congruence A.model} {a : Rel T A} :
    radical T A d ≤ a ↔ d ≤ a.con :=
  gen_le.trans ⟨fun h _ _ => h _ _,fun h _ _ e => h e⟩

theorem radical_mono {d e : Congruence A.model} (h : d ≤ e) :
    radical T A d ≤ radical T A e :=
  radical_le.mpr (trans h (radical_le.mp (refl _)))

theorem radical_fix (a : Rel T A) : radical T A a.con = a :=
  antisymm (radical_le.mpr (refl _)) (radical_le.mp (refl _))

theorem radical_join (d e : Congruence A.model) :
    radical T A (d ⊔ e) = radical T A d ⊔ radical T A e := by
  apply antisymm
  · exact radical_le.mpr (join_le.mpr ⟨radical_le.mp (jl _ _),radical_le.mp (jr _ _)⟩)
  · exact join_le.mpr ⟨radical_mono (Congruence.leftJoin _ _),
      radical_mono (Congruence.rightJoin _ _)⟩

def ExtensionProperty (T : Clause S → Prop) (A : Alg S) :=
  ∀ d e : Congruence A.model, radical T A (d ⊓ e) = radical T A d ⊓ radical T A e

theorem rd_of_extension (cd : Congruence.Distributive A.model)
    (ep : ExtensionProperty T A) : RD T A := by
  intro a b c
  have h := radical_mono (T := T) (A := A) (cd a.con b.con c.con)
  rw [ep,radical_join,radical_join,ep,ep,radical_fix,radical_fix,radical_fix] at h
  exact h

theorem extension_of_all (h : ∀ d : Congruence A.model, ModelsOf T (factor A d)) :
    ExtensionProperty T A := by
  intro d e
  let a : Rel T A := ⟨d,(quotient_iff d).mp (h d)⟩
  let b : Rel T A := ⟨e,(quotient_iff e).mp (h e)⟩
  apply antisymm
  · exact le_meet.mpr ⟨radical_mono (le_meet.mp (refl _)).1,
      radical_mono (le_meet.mp (refl _)).2⟩
  change radical T A a.con ⊓ radical T A b.con ≤ _
  rw [radical_fix,radical_fix]
  have k : (a ⊓ b).con ≤ d ⊓ e := le_meet.mpr ⟨ml a b,mr a b⟩
  exact trans (α := Congruence A.model) k (radical_le.mp (refl _))
end Rel
end UniversalAlgebra.Quasi
