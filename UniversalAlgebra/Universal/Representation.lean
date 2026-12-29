import UniversalAlgebra.Universal.Basic

namespace UniversalAlgebra.Horn.UC
universe s r u v
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L}
abbrev Negative (A : Obj L) := {a : Fact L A // ¬ A.trueAt a}

/-- A finite signed diagram must be realized by a single map. -/
theorem localMap {K : ClassOf.{s,r,v} L} (h : Models (Laws K) A)
    (p : List (Row A)) (q : List (Negative A)) :
    ∃ B, K B ∧ ∃ g : A → B, (∀ w ∈ p, Row.OK B g w) ∧
      ∀ a ∈ q, ¬ B.trueAt (a.val.map g) := by
  obtain ⟨m,e,d,k⟩ := TermOn.finiteCodes
    (p.flatMap Row.support ++ q.flatMap (fun a => a.val.support))
  let c : UniversalClause L := ⟨m,p.map (Row.code e),q.map (fun a => a.val.map (Term.var ∘ e))⟩
  apply Classical.byContradiction
  intro bad
  have law : Laws K c := by
    intro B b ρ g
    apply Classical.byContradiction
    intro z
    refine bad ⟨B,b,ρ ∘ e,fun w t => (Row.eval_code e ρ w).mp
      (g _ (List.mem_map.mpr ⟨w,t,rfl⟩)),?_⟩
    intro a t y
    apply z
    refine ⟨_,List.mem_map.mpr ⟨a,t,rfl⟩,?_⟩
    unfold Sat
    rw [Fact.map_map]
    exact y
  have hp : ∀ t ∈ c.premises, Sat A d t := by
    intro t ht
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp ht
    exact Row.realize e d w fun x hx => k x (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨w,g,hx⟩))
  obtain ⟨t,ht,z⟩ := h c law d hp
  obtain ⟨a,g,rfl⟩ := List.mem_map.mp ht
  unfold Sat at z
  rw [Fact.map_map,Fact.fix a.val (A.eval d ∘ Term.var ∘ e)
    (fun x hx => k x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,g,hx⟩)))] at z
  exact a.property z

variable {K : ClassOf.{s,r,max s r u} L} {M : Obj.{s,r,max s r u} L}
theorem representation (h : Models (Laws K) M) : 𝕌 K M := by
  -- Tag positive and negative requirements so either side may be empty.
  let ok := fun (D : Obj.{s,r,max s r u} L) (f : M → D) (w : Row M ⊕ Negative M) =>
    Sum.elim (Row.OK D f) (fun a : Negative M => ¬ D.trueAt (a.val.map f)) w
  obtain ⟨U,B,b,g,_,rows⟩ := IndexFilter.realizeDiagram K (fun D (_ : M → D) => True) ok (by
    intro l
    obtain ⟨D,k,f,p,q⟩ := localMap h (l.filterMap Sum.getLeft?) (l.filterMap Sum.getRight?)
    refine ⟨D,k,f,trivial,?_⟩
    rintro (w|a) t
    · exact p w (List.mem_filterMap.mpr ⟨_,t,rfl⟩)
    · exact q a (List.mem_filterMap.mpr ⟨_,t,rfl⟩))
  let d := agreement U B
  let t : M → pi B := fun x i => g i x
  let f := diagramHom (M := M) U B g (fun w => rows (.inl w))
  refine ⟨_,⟨_,B,U,b,rfl⟩,f,f.embeds_iff.mpr ?_⟩
  intro a e
  apply Classical.byContradiction
  intro n
  have neg : U.mem (fun i => ¬ (B i).trueAt (a.map (g i))) := rows (.inr ⟨a,n⟩)
  have pos := (d.exact_q (a.map t)).mp (by rw [Fact.map_map]; exact e)
  change U.mem (fun i => (B i).trueAt ((a.map t).map (proj B i).toFun)) at pos
  obtain ⟨i,y,z⟩ := U.witness (U.both pos neg)
  rw [Fact.map_map] at y
  exact z y

theorem generated (K : ClassOf.{s,r,max s r u} L) :
    𝕌 K = (incidence L).cl K := by
  funext M
  apply propext
  refine ⟨?_,representation⟩
  rintro ⟨_,⟨I,D,U,k,rfl⟩,f,e⟩ c l
  exact sub f e (ultra_holds U D (U.up U.full fun i _ => l _ (k i)))

theorem extensive (h : K M) : 𝕌 K M := by
  rw [generated]
  exact (incidence L).ext h

theorem monotone {J : ClassOf L} (i : ∀ A, K A → J A) (h : 𝕌 K M) : 𝕌 J M := by
  rw [generated] at h ⊢
  exact (incidence L).mono i h

theorem idempotent (K : ClassOf.{s,r,max s r u} L) : 𝕌 (𝕌 K) = 𝕌 K := by
  rw [generated,generated]
  exact (incidence L).idem K

theorem fixed (K : ClassOf.{s,r,max s r u} L) : 𝕌 K = K ↔ ∃ T, K = Models T := by
  rw [generated]
  constructor
  · exact fun h => ⟨Laws K,h.symm⟩
  rintro ⟨T,rfl⟩
  funext M
  exact propext ⟨fun h c t => h c (fun _ k => k c t),fun k _ l => l _ k⟩

theorem least {T : Theory L} (i : ∀ A, K A → Models T A) (h : 𝕌 K M) :
    Models T M := by
  rw [generated] at h
  exact fun c t => h c (fun A k => i A k c t)

theorem closed_iff (K : ClassOf.{s,r,max s r u} L) :
    𝕌 K = K ↔ (∀ A, 𝕊 K A → K A) ∧ (∀ A, ℙᵤ K A → K A) := by
  constructor
  · intro e
    obtain ⟨T,rfl⟩ := (fixed K).mp e
    constructor
    · rintro A ⟨B,b,f,g⟩ c t
      exact sub f g (b c t)
    · rintro _ ⟨I,D,U,k,rfl⟩ c t
      exact ultra_holds U D (U.up U.full fun i _ => k i c t)
  · rintro ⟨s,p⟩
    funext A
    apply propext
    refine ⟨?_,extensive⟩
    rintro ⟨B,b,f,g⟩
    exact s A ⟨B,p B b,f,g⟩
end UniversalAlgebra.Horn.UC
