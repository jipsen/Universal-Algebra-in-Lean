import UniversalAlgebra.Admissibility.Basic

namespace UniversalAlgebra.Quasi
open Birkhoff
universe u
variable {S : Nat → Type u} {T : Clause S → Prop} {K : ClassOf S} {n : Nat}

def freeOfRank (T : Clause S → Prop) (n : Nat) : Alg S :=
  ⟨Free (EquationalPart T) (Fin n),Free.raw (Free.model (EquationalPart T) (Fin n)).ops⟩

/-- Relabel generators. A fallback free element in the injectivity proof
avoids assuming that a rank-zero free algebra is inhabited. -/
theorem rank_embeds (T : Clause S → Prop) (n : Nat) :
    𝕊 (singleton (omega T)) (freeOfRank T n) := by
  let g := Free.lift (Free.model (EquationalPart T) Nat)
    (fun i : Fin n => Free.gen (EquationalPart T) i.val)
  refine ⟨omega T,rfl,⟨g.toFun,g.map_op⟩,?_⟩
  intro x y e
  let τ := fun i : Nat => if h : i < n then Free.gen (EquationalPart T) (⟨i,h⟩ : Fin n) else x
  let f := Free.lift (Free.model (EquationalPart T) (Fin n)) τ
  have idf : f.comp g = Hom.id _ := by
    apply Free.hom_ext
    intro i
    change τ i.val = Free.gen (EquationalPart T) i
    simp [τ,i.isLt]
  have eq : (f.comp g) x = (f.comp g) y := congrArg f.toFun e
  rw [idf] at eq
  exact eq

def RankBound (K : ClassOf S) (n : Nat) :=
  ∀ A, K A → ∃ e : A → Fin n, ∀ i j, e i = e j → i = j

theorem generator_id (gen : ModelsOf T = ℚ K) : EquationalPart T = Id K := by
  unfold EquationalPart
  rw [gen]
  funext m l r
  apply propext
  constructor
  · intro h B b
    apply h
    rw [generated]
    exact fun _ k => k _ b
  · intro h B b
    exact @Models.holds S (Id K) B B.model.ops (hsp_iff.mp (quasi_le_variety _ b)) m l r h

theorem rank_separates (gen : ModelsOf T = ℚ K) (bound : RankBound K n) :
    Separates (singleton (freeOfRank T n)) (omega T) := by
  classical
  intro x y ne
  obtain ⟨p,rfl⟩ := Free.ofTerm_surjective (EquationalPart T) x
  obtain ⟨q,rfl⟩ := Free.ofTerm_surjective (EquationalPart T) y
  apply Classical.byContradiction
  intro bad
  apply ne
  apply (Free.ofTerm_eq (EquationalPart T)).mpr
  rw [generator_id gen]
  apply (kernel_iff K p q).mpr
  intro B b ρ
  obtain ⟨e,inj⟩ := bound B b
  have inv : ∀ i, ∃ z : B, ∀ x, e x = i → z = x := by
    intro i
    by_cases h : ∃ x, e x = i
    · obtain ⟨x,h⟩ := h
      exact ⟨x,fun y t => inj x y (h.trans t.symm)⟩
    · exact ⟨ρ 0,fun x t => False.elim (h ⟨x,t⟩)⟩
  obtain ⟨d,hd⟩ := Classical.skolem.mp inv
  let g := Free.lift (Free.model (EquationalPart T) (Fin n))
    (fun i => Free.gen (EquationalPart T) (e (ρ i)))
  have eq : g (Free.ofTerm (EquationalPart T) p) = g (Free.ofTerm (EquationalPart T) q) :=
    Classical.byContradiction fun t => bad ⟨freeOfRank T n,rfl,⟨g.toFun,g.map_op⟩,t⟩
  have m : ModelsOf T B := by rw [gen,generated]; exact fun _ k => k B b
  let a := asModel (member_models m)
  let f := Free.lift a d
  have comp : f.comp g = Free.lift a ρ := by
    apply Free.hom_ext
    intro i
    exact hd _ _ rfl
  have z : (f.comp g) (Free.ofTerm (EquationalPart T) p) = (f.comp g) (Free.ofTerm (EquationalPart T) q) :=
    congrArg f.toFun eq
  rw [comp] at z
  exact z

theorem admissible_rank (gen : ModelsOf T = ℚ K) (bound : RankBound K n)
    (c : Clause S) : Admissible T c ↔ Holds (freeOfRank T n) c := by
  rw [admissible_iff]
  constructor
  · intro h
    obtain ⟨_,rfl,j,k⟩ := rank_embeds T n
    exact separated (K := singleton (omega T))
      (fun x y ne => ⟨_,rfl,j,mt (@k x y) ne⟩) (by rintro _ rfl; exact h)
  · intro h
    exact separated (rank_separates gen bound) (by rintro _ rfl; exact h)

theorem sc_rank (gen : ModelsOf T = ℚ K) (bound : RankBound K n) :
    StructurallyComplete T ↔ ∀ B, K B → ℚ (singleton (freeOfRank T n)) B := by
  rw [sc_of_generators gen,generated]
  have e : Laws (singleton (freeOfRank T n)) = Admissible T := by
    funext c
    rw [admissible_rank gen bound]
    apply propext
    constructor
    · exact fun h => h _ rfl
    · intro h
      rintro _ rfl
      exact h
  rw [e]
  exact ⟨fun h B b => core_iff.mp (h B b),fun h B b => core_iff.mpr (h B b)⟩

theorem finite_bound (fin : FiniteGenerators K) : ∃ m, RankBound K m := by
  classical
  obtain ⟨L,l⟩ := fin.1
  suffices ∀ M : List (Alg S), ∃ m, ∀ B ∈ M, K B →
      ∃ e : B → Fin m, ∀ x y, e x = e y → x = y by
    obtain ⟨m,k⟩ := this L
    exact ⟨m,fun B b => k B (l B b) b⟩
  intro M
  induction M with
  | nil => exact ⟨0,by simp⟩
  | cons B M ih =>
    obtain ⟨m,k⟩ := ih
    by_cases b : K B
    · obtain ⟨N,t⟩ := fin.2 B b
      obtain ⟨r,e,d,z⟩ := TermOn.finiteCodes N
      refine ⟨r+m,?_⟩
      intro A a h
      rcases List.mem_cons.mp a with g|g
      · subst A
        refine ⟨fun x => ⟨(e x).val,by omega⟩,?_⟩
        intro x y eq
        have v : e x = e y := Fin.ext (congrArg (@Fin.val (r+m)) eq)
        exact (z x (t x)).symm.trans ((congrArg d v).trans (z y (t y)))
      obtain ⟨f,i⟩ := k A g h
      exact ⟨fun x => ⟨(f x).val,by omega⟩,fun x y eq => i x y (Fin.ext (congrArg (@Fin.val (r+m)) eq))⟩
    · refine ⟨m,?_⟩
      intro A a h
      exact k A ((List.mem_cons.mp a).resolve_left fun t => b (t ▸ h)) h

theorem finite_rank_reduction (gen : ModelsOf T = ℚ K) (fin : FiniteGenerators K) :
    ∃ n, ∀ c, Admissible T c ↔ Holds (freeOfRank T n) c := by
  obtain ⟨m,b⟩ := finite_bound fin
  exact ⟨m,admissible_rank gen b⟩

end UniversalAlgebra.Quasi
