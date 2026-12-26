import Equational.Horn.Diagram

namespace Equational.Horn
open CompleteOrder
universe s r u v
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L} {T : Theory L}

namespace Con
theorem support {I : Type v} (f : I → Con T A) {a} (h : (iSup f).has a) :
    ∃ l : List I, ∀ d : Con T A, (∀ i ∈ l, f i ≤ d) → d.has a := by
  let P := fun a => ∃ i, (f i).has a
  have g : iSup f ≤ gen T A P := iSup_le fun i _ t => Proof.given ⟨i,t⟩
  have e : Proof T A P a := g a h
  clear h
  induction e with
  | given k =>
    obtain ⟨i,k⟩ := k
    exact ⟨[i],fun _ l => l i (by simp) _ k⟩
  | true_ t => exact ⟨[],fun d _ => d.base _ t⟩
  | sym _ i =>
    obtain ⟨l,k⟩ := i
    exact ⟨l,fun d z => d.sym (k d z)⟩
  | tr _ _ i j =>
    obtain ⟨l,k⟩ := i
    obtain ⟨m,t⟩ := j
    exact ⟨l ++ m,fun d z => d.tr (k d fun _ a => z _ (List.mem_append_left _ a))
      (t d fun _ a => z _ (List.mem_append_right _ a))⟩
  | op op x y _ i =>
    obtain ⟨l,k⟩ := Classical.skolem.mp i
    exact ⟨(List.ofFn l).flatMap id,fun d z => d.op op x y fun i =>
      k i d fun _ t => z _ (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,t⟩)⟩
  | subst p x y _ _ i j =>
    obtain ⟨l,k⟩ := Classical.skolem.mp i
    obtain ⟨m,b⟩ := j
    exact ⟨m ++ (List.ofFn l).flatMap id,fun d z => d.subst p x y (fun i =>
      k i d fun _ t => z _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,t⟩)))
      (b d fun _ t => z _ (List.mem_append_left _ t))⟩
  | rule c k ρ _ i =>
    obtain ⟨l,b⟩ := Classical.skolem.mp (fun j : {a // a ∈ c.premises} => i j.val j.property)
    exact ⟨c.premises.attach.flatMap l,fun d z => d.rule c k ρ fun a t =>
      b ⟨a,t⟩ d fun _ y => z _ (List.mem_flatMap.mpr ⟨⟨a,t⟩,List.mem_attach _ _,y⟩)⟩

def principal (T : Theory L) (A : Obj L) (a : Fact L A) := gen T A (fun b => a = b)
theorem principal_le {a : Fact L A} {d : Con T A} :
    principal T A a ≤ d ↔ d.has a :=
  gen_le.trans ⟨fun k => k _ rfl,fun h _ e => e ▸ h⟩

theorem compact (a : Fact L A) : Compact.{max r u,v} (principal T A a) := by
  intro I f h
  obtain ⟨l,k⟩ := support f (principal_le.mp h)
  exact ⟨l,fun d z => principal_le.mpr (k d z)⟩

theorem algebraic : Algebraic.{max r u,max r u} (Con T A) := by
  intro d
  let f := fun i : Subtype d.has => principal T A i.val
  exact ⟨_,f,fun _ => compact _,antisymm (iSup_le fun i => principal_le.mpr i.property)
    (fun a h => principal_le.mp (le_iSup f ⟨a,h⟩))⟩

def CMI (d : Con T A) := ∀ P : Con T A → Prop, infimum P = d → P d
theorem cmi_iff (d : Con T A) : d.CMI ↔
    ∃ a, ¬ d.has a ∧ ∀ e : Con T A, d ≤ e → ¬ e ≤ d → e.has a := by
  constructor
  · intro h
    let P := fun c : Con T A => d ≤ c ∧ ¬ c ≤ d
    have k : ¬ infimum P ≤ d := fun g =>
      (h P (antisymm g (greatest fun _ t => t.1))).2 (refl _)
    apply Classical.byContradiction
    intro z
    apply k
    intro a g
    exact Classical.byContradiction fun t => z ⟨a,t,fun c l n => g c ⟨l,n⟩⟩
  · rintro ⟨a,n,k⟩ P rfl
    apply Classical.byContradiction
    intro t
    apply n
    intro d g
    exact k d (lower g) (fun e => t ((antisymm e (lower g)) ▸ g))

theorem separate (d : Con T A) {a} (n : ¬ d.has a) :
    ∃ e, d ≤ e ∧ e.CMI ∧ ¬ e.has a := by
  obtain ⟨e,l,b,k⟩ := maximal_avoiding (compact a) (b := d) (mt principal_le.mp n)
  have t := mt principal_le.mpr b
  exact ⟨e,l,(cmi_iff e).mpr ⟨a,t,fun c g z => principal_le.mp (k c g z)⟩,t⟩
end Con

def RSI (T : Theory L) (A : Obj L) := (⊥ : Con T A).CMI
def points (T : Theory L) (A : Obj L) := Models T A ∧ RSI T A

theorem rsi_iff (m : Models T A) : RSI T A ↔
    ∃ a, ¬ A.trueAt a ∧ ∀ d : Con T A, ¬ d ≤ ⊥ → d.has a := by
  rw [RSI,Con.cmi_iff]
  exact ⟨fun ⟨a,h,k⟩ => ⟨a,mt (Con.bottom m _).mpr h,fun d => k d (bot_le _)⟩,
    fun ⟨a,h,k⟩ => ⟨a,mt (Con.bottom m _).mp h,fun d _ => k d⟩⟩

theorem fact_surj {B : Obj.{s,r,v} L} {f : Hom A B} (o : f.Onto) (a : Fact L B) :
    ∃ b : Fact L A, b.map f.toFun = a := by
  cases a with
  | eq x y =>
    obtain ⟨p,rfl⟩ := o x
    obtain ⟨q,rfl⟩ := o y
    exact ⟨.eq p q,rfl⟩
  | rel p x =>
    obtain ⟨t,rfl⟩ := liftTuple f.toFun o x
    exact ⟨.rel p t,rfl⟩

theorem factor_rsi (c : Con T A) (m : c.CMI) : RSI T c.quotient := by
  obtain ⟨a,n,k⟩ := (Con.cmi_iff c).mp m
  refine (rsi_iff c.model).mpr ⟨a.map c.q.toFun,mt (c.exact_q a).mp n,?_⟩
  intro d nd
  let b := Con.kernel (d.q.comp c.q) d.model
  have e (z : Fact L A) : b.has z ↔ d.has (z.map c.q.toFun) := by
    rw [← d.exact_q,Fact.map_map]
    exact Iff.rfl
  apply (e a).mp
  apply k b (fun z t => (e z).mpr (d.base _ ((c.exact_q _).mpr t)))
  intro l
  apply nd
  intro t g
  obtain ⟨z,rfl⟩ := fact_surj c.onto t
  exact (Con.bottom c.model _).mpr ((c.exact_q _).mpr (l _ ((e z).mpr g)))

def Subdirect {I : Type v} {D : I → Obj.{s,r,u} L} (f : Hom A (pi D)) :=
  f.Embeds ∧ ∀ i, ((proj D i).comp f).Onto

def 𝕊𝔻 (K : ClassOf.{s,r,u} L) : ClassOf.{s,r,u} L := fun M =>
  ∃ (I : Type u) (D : I → Obj.{s,r,u} L), (∀ i, K (D i)) ∧
    ∃ f : Hom M (pi D), Subdirect f

theorem representation (T : Theory L) :
    𝕊𝔻 (points T) = (Models T : ClassOf.{s,r,max r u} L) := by
  funext B
  apply propext
  constructor
  · rintro ⟨I,D,k,f,g⟩ c t
    exact sub_holds f g.1 (pi_holds D fun i => (k i).1 c t)
  intro m
  let I := {c : Con T B // c.CMI}
  let D := fun i : I => i.val.quotient
  let f := lift (D := D) (fun i => i.val.q)
  refine ⟨I,D,fun i => ⟨i.val.model,factor_rsi _ i.property⟩,f,
    (f.embeds_iff).mpr ?_,fun i => i.val.onto⟩
  intro a h
  apply Classical.byContradiction
  intro n
  obtain ⟨c,_,k,z⟩ := (⊥ : Con T B).separate (mt (Con.bottom m a).mp n)
  have e := (pi_fact D _).mp h ⟨c,k⟩
  rw [Fact.map_map] at e
  exact z ((c.exact_q a).mp e)
end Equational.Horn
