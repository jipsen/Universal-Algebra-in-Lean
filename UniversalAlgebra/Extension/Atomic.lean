import UniversalAlgebra.Horn.Subdirect
namespace UniversalAlgebra.Horn
universe s r u
variable {L : Signature.{s,r}}
def ℍ (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L := fun A => ∃ B, K B ∧ ∃ f : Hom B A, f.Onto
def 𝕍 (K : ClassOf L) := ℍ (𝕊 (ℙ K))
abbrev Atomic (L : Signature) := ∀ n, Atom L n → Prop
def ModAt (T : Atomic L) : ClassOf L := fun A => ∀ n a, T n a → ∀ ρ, Sat A ρ a
def At (K : ClassOf L) : Atomic L := fun _ a => ∀ A, K A → ∀ ρ, Sat A ρ a

theorem v_preserve {K : ClassOf L} {T : Atomic L} (h : ∀ A, K A → ModAt T A)
    {A} (k : 𝕍 K A) : ModAt T A := by
  obtain ⟨B,⟨_,⟨I,D,d,rfl⟩,g,e⟩,f,o⟩ := k
  intro n a p ρ
  obtain ⟨τ,rfl⟩ := liftTuple f.toFun o ρ
  apply f.sat
  apply g.embeds_iff.mp e
  rw [g.natural]
  apply (pi_fact D _).mpr
  intro i
  rw [(proj D i).natural]
  exact h _ (d i) n a p _

namespace Atomic
variable (K : ClassOf.{s,r,max s r u} L) (A : Obj.{s,r,max s r u} L)
abbrev raw (L : Signature) (X : Type u) : Obj L :=
  ⟨⟨TermOn L.Func X,Free.raw TermOn.ops⟩,fun {_} _ _ => False⟩
abbrev send {X : Type u} {B : Obj L} (ρ : X → B) : Hom (raw L X) B :=
  ⟨⟨@TermOn.eval L.Func _ B B.ops ρ,fun {_} _ _ => rfl⟩,fun {_} _ _ => False.elim⟩
def common : Con (empty L) (raw L A) :=
  CompleteOrder.infimum fun d => ∃ B, K B ∧ ∃ ρ : A → B,
    d = Con.kernel (send ρ) (T := empty L) (fun _ k => False.elim k)

theorem common_iff (a : Fact L (raw L A)) :
    (common K A).has a ↔ ∀ B, K B → ∀ ρ : A → B, B.trueAt (a.map (send ρ).toFun) := by
  constructor
  · exact fun h B k ρ => h _ ⟨B,k,ρ,rfl⟩
  · rintro h d ⟨B,k,ρ,rfl⟩
    exact h B k ρ

theorem product : 𝕊 (ℙ K) (common K A).quotient := by
  apply sp_iff.{s,r,max s u}.mpr
  intro a n
  let c := common K A
  obtain ⟨b,rfl⟩ := fact_surj c.onto a
  apply Classical.byContradiction
  intro h
  apply n
  apply (c.exact_q _).mpr
  apply (common_iff K A _).mpr
  intro B k ρ
  let f := c.lift (send ρ) (fun t e => (common_iff K A t).mp e B k ρ)
  apply Classical.byContradiction
  intro p
  refine h ⟨B,k,f,?_⟩
  rw [Fact.map_map]
  exact p

theorem encode_eval {n} (e : A → Fin n) {B : Obj.{s,r,max s r u} L}
    (ρ : Fin n → B) (t : TermOn L.Func A) :
    send (B := B) (ρ ∘ e) t = B.eval ρ (t.encode e) := by
  induction t with
  | var => rfl
  | app f t ih => exact congrArg (B.act f) (funext ih)

theorem code (a : Fact L (raw L A)) :
    ∃ n, ∃ e : A → Fin n, ∃ d : Fin n → A, ∃ b : Atom L n,
      b.map ((raw L A).eval (TermOn.var ∘ d)) = a ∧
      ∀ (B : Obj.{s,r,max s r u} L) (ρ : Fin n → B),
        a.map (send (B := B) (ρ ∘ e)).toFun = b.map (B.eval ρ) := by
  cases a with
  | eq x y =>
    obtain ⟨n,e,d,h,k⟩ := TermOn.finiteContext x y
    refine ⟨n,e,d,.eq (x.encode e) (y.encode e),?_,?_⟩
    · exact (congrArg (fun v => Fact.eq v _) h).trans (congrArg (Fact.eq x) k)
    · intro B ρ
      exact (congrArg (fun v => Fact.eq v _) (encode_eval A e (B := B) ρ x)).trans
        (congrArg (Fact.eq _) (encode_eval A e (B := B) ρ y))
  | rel p t =>
    obtain ⟨n,e,d,h⟩ := TermOn.finiteCodes ((List.ofFn t).flatMap TermOn.support)
    refine ⟨n,e,d,.rel p (fun i => (t i).encode e),congrArg (Fact.rel p) (funext ?_),?_⟩
    · intro i
      exact TermOn.decode e d (t i) fun x m => h x (List.mem_flatMap.mpr
        ⟨t i,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩)
    · exact fun B ρ => congrArg (Fact.rel p) (funext fun i => encode_eval A e (B := B) ρ (t i))

theorem factor (h : ModAt (At K) A) (a : Fact L (raw L A)) (p : (common K A).has a) :
    A.trueAt (a.map (send (B := A) id).toFun) := by
  obtain ⟨n,e,d,b,q,r⟩ := code A a
  rw [← q,(send (B := A) id).natural]
  apply h
  intro B k ρ
  unfold Sat
  rw [← r]
  exact (common_iff K A _).mp p B k _
end Atomic
open Atomic
theorem atomic_hsp (K : ClassOf.{s,r,max s r u} L) : 𝕍 K = ModAt (At K) := by
  funext A
  apply propext
  refine ⟨v_preserve (fun B k _ _ e => e B k),fun h => ?_⟩
  exact ⟨_,product K A,(common K A).lift (send (B := A) id) (factor K A h),
    fun y => ⟨(common K A).q (TermOn.var y),rfl⟩⟩

theorem atomic_fixed (K : ClassOf.{s,r,max s r u} L) :
    𝕍 K = K ↔ ∃ T, K = ModAt T := by
  constructor
  · exact fun h => ⟨At K,h.symm.trans (atomic_hsp K)⟩
  · rintro ⟨T,rfl⟩
    funext A
    apply propext
    refine ⟨v_preserve (fun _ h => h),fun h => ?_⟩
    rw [atomic_hsp.{s,r,u}]
    exact fun _ _ e => e A h
end UniversalAlgebra.Horn
