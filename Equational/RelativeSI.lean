import Equational.Isomorphism
import Equational.RelCon

namespace Equational.Quasi
open Birkhoff CompleteOrder
universe u
variable {S : Nat → Type u} {T : Clause S → Prop} {A : Alg S}
namespace Rel

def CMI (a : Rel T A) := ∀ P : Rel T A → Prop, infimum P = a → P a

theorem cmi_iff (a : Rel T A) : a.CMI ↔
    ∃ x y, ¬ a.con.r x y ∧ ∀ d : Rel T A, a ≤ d → ¬ d ≤ a → d.con.r x y := by
  constructor
  · intro h
    let P := fun d : Rel T A => a ≤ d ∧ ¬ d ≤ a
    have k : ¬ infimum P ≤ a := fun e =>
      (h P (antisymm e (greatest fun _ g => g.1))).2 (refl _)
    apply Classical.byContradiction
    intro bad
    apply k
    intro x y e
    exact Classical.byContradiction fun ne => bad ⟨x,y,ne,fun d g l => lower
      (p := P) (a := d) ⟨g,l⟩ e⟩
  · rintro ⟨x,y,ne,h⟩ P rfl
    apply Classical.byContradiction
    intro bad
    apply ne
    apply (Congruence.inf_iff (fun i : Subtype P => i.val.con)).mpr
    intro i
    exact h i.val (lower i.property) (fun k => bad ((antisymm k (lower i.property)) ▸ i.property))

theorem separate (a : Rel T A) {x y} (h : ¬ a.con.r x y) :
    ∃ d : Rel T A, a ≤ d ∧ d.CMI ∧ ¬ d.con.r x y := by
  let B := basis T A
  have e (d : Rel T A) : B.gen [(x,y)] ≤ d ↔ d.con.r x y := by
    rw [B.test]
    simp [B,basis]
  obtain ⟨d,g,n,k⟩ := maximal_avoiding (B.compact_gen supports [(x,y)]) (b := a)
    (fun t => h ((e _).mp t))
  have ne := mt (e d).mpr n
  exact ⟨d,g,(cmi_iff d).mpr ⟨x,y,ne,fun b l r => (e _).mp (k b l r)⟩,ne⟩

theorem meet_cmi (a : Rel T A) :
    infimum (fun d : Rel T A => a ≤ d ∧ d.CMI) = a := by
  apply antisymm _ (greatest fun _ h => h.1)
  intro x y e
  apply Classical.byContradiction
  intro n
  obtain ⟨d,g,k,b⟩ := a.separate n
  exact b (lower (p := fun d : Rel T A => a ≤ d ∧ d.CMI) (a := d) ⟨g,k⟩ e)
end Rel

def RSI (T : Clause S → Prop) (A : Alg S) := (⊥ : Rel T A).CMI

theorem rsi_pair (h : ModelsOf T A) : RSI T A ↔
    ∃ x y : A, x ≠ y ∧ ∀ d : Rel T A, ¬ d ≤ ⊥ → d.con.r x y := by
  rw [RSI,Rel.cmi_iff]
  exact ⟨fun ⟨x,y,n,k⟩ => ⟨x,y,mt (Rel.zero h).mpr n,fun d => k d (bot_le _)⟩,
    fun ⟨x,y,n,k⟩ => ⟨x,y,mt (Rel.zero h).mp n,fun d _ => k d⟩⟩

theorem factor_rsi (a : Rel T A) (h : a.CMI) : RSI T (factor A a.con) := by
  obtain ⟨x,y,n,k⟩ := (Rel.cmi_iff a).mp h
  let q := a.con.mkQ
  refine (rsi_pair a.model).mpr ⟨q x,q y,mt a.con.mkQ_eq_mkQ.mp n,?_⟩
  intro d nd
  let g := d.con.mkQ.comp q
  let b := Rel.kernel (A := A) (B := factor _ d.con) g d.model
  have l : a ≤ b := fun _ _ t => congrArg d.con.mkQ.toFun (a.con.mkQ_eq_mkQ.mpr t)
  apply d.con.mkQ_eq_mkQ.mp
  apply k b l
  intro r
  apply nd
  intro u v e
  obtain ⟨i,rfl⟩ := a.con.mkQ_surjective u
  obtain ⟨j,rfl⟩ := a.con.mkQ_surjective v
  exact (Rel.zero a.model).mpr (a.con.mkQ_eq_mkQ.mpr (r (d.con.mkQ_eq_mkQ.mpr e)))

def points (T : Clause S → Prop) : ClassOf S := fun A => ModelsOf T A ∧ RSI T A

theorem representation (T : Clause S → Prop) : 𝕊𝔻 (points T) = ModelsOf T := by
  funext A
  apply propext
  constructor
  · intro h c k
    exact separated (sub_product_iff.mp (sd_sub_product h)) (fun _ b => b.1 c k)
  intro h
  let I := {d : Rel T A // d.CMI}
  let B := fun i : I => factor A i.val.con
  refine ⟨I,B,fun i => ⟨i.val.model,factor_rsi _ i.property⟩,
    Algebra.lift (X := B) (fun i => i.val.con.mkQ),?_,?_⟩
  · intro x y e
    apply Classical.byContradiction
    intro n
    obtain ⟨d,_,k,g⟩ := (⊥ : Rel T A).separate (mt (Rel.zero h).mp n)
    exact g (d.con.mkQ_eq_mkQ.mp (congrFun e ⟨d,k⟩))
  · exact fun i => i.val.con.mkQ_surjective

theorem coordinate (h : ModelsOf T A) : RSI T A ↔
    ∀ {I : Type u} (B : I → Alg S), (∀ i, ModelsOf T (B i)) →
      ∀ e : Algebra.Hom A (Algebra.pi B), Algebra.Subdirect e →
        ∃ i, ∀ ⦃x y⦄, e x i = e y i → x = y := by
  constructor
  · intro r I B hb e he
    obtain ⟨x,y,n,k⟩ := (rsi_pair h).mp r
    apply Classical.byContradiction
    intro bad
    apply n
    apply he.injective
    funext i
    apply k (Rel.kernel ((Algebra.proj B i).comp e) (hb i))
    exact fun l => bad ⟨i,fun _ _ z => (Rel.zero h).mp (l z)⟩
  · intro test
    have sd : 𝕊𝔻 (points T) A := by rw [representation]; exact h
    obtain ⟨I,B,hb,e,he⟩ := sd
    obtain ⟨i,g⟩ := test B (fun i => (hb i).1) e he
    let f := (Algebra.proj B i).comp e
    let iso := Iso.ofBijective f g (he.onto i)
    obtain ⟨x,y,n,k⟩ := (rsi_pair (hb i).1).mp (hb i).2
    refine (rsi_pair h).mpr ⟨iso.inv x,iso.inv y,fun t =>
      n ((iso.hom_inv_apply x).symm.trans ((congrArg f.toFun t).trans (iso.hom_inv_apply y))),?_⟩
    intro d nd
    apply d.con.mkQ_eq_mkQ.mp
    apply k (Rel.kernel (A := B i) (B := factor _ d.con) (d.con.mkQ.comp iso.inv) d.model)
    intro l
    apply nd
    intro a b z
    apply (Rel.zero h).mpr
    apply g
    apply (Rel.zero (hb i).1).mp
    apply l
    change d.con.mkQ (iso.inv (iso.hom a)) = d.con.mkQ (iso.inv (iso.hom b))
    rw [iso.inv_hom_apply,iso.inv_hom_apply]
    exact d.con.mkQ_eq_mkQ.mpr z
end Equational.Quasi
