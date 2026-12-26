import Equational.Ultraproduct

namespace Equational
open Birkhoff
universe u
namespace Quasi
variable {S : Nat → Type u}

abbrev Eqn (S : Nat → Type u) (n : Nat) := Term S n × Term S n
structure Clause (S : Nat → Type u) where
  n : Nat
  assumptions : List (Eqn S n)
  goal : Eqn S n

def Sat (A : Alg S) {n} (r : Fin n → A) (e : Eqn S n) : Prop :=
  @eval S n A A.model.ops r e.1 = @eval S n A A.model.ops r e.2

def Holds (A : Alg S) (c : Clause S) : Prop :=
  ∀ r : Fin c.n → A, (∀ e ∈ c.assumptions, Sat A r e) → Sat A r c.goal

def ModelsOf (T : Clause S → Prop) : ClassOf S := fun A => ∀ c, T c → Holds A c
def Laws (K : ClassOf S) (c : Clause S) := ∀ A, K A → Holds A c
def ℚ (K : ClassOf S) := 𝕊 (ℙ (ℙᵤ K))

theorem separated {K : ClassOf S} {A : Alg S} {c : Clause S}
    (h : Separates K A) (l : Laws K c) : Holds A c := by
  intro r hr
  unfold Sat
  apply Classical.byContradiction
  intro ne
  obtain ⟨B,k,f,d⟩ := h _ _ ne
  apply d
  rw [f.map_term,f.map_term]
  apply l B k
  intro e he
  unfold Sat
  rw [← f.map_term,← f.map_term]
  exact congrArg f.toFun (hr e he)

theorem ultraproduct {K : ClassOf S} {c : Clause S} (l : Laws K c) :
    Laws (ℙᵤ K) c := by
  rintro _ ⟨I,B,U,k,rfl⟩ ρ h
  let q := (U.agreement B).mkQ
  obtain ⟨r,rfl⟩ := liftTuple q (U.agreement B).mkQ_surjective ρ
  let s := fun i => (Algebra.proj B i).toFun ∘ r
  have eq (e : Eqn S c.n) :
      Sat (U.product B) (q.toFun ∘ r) e ↔ U.mem (fun i => Sat (B i) (s i) e) := by
    unfold Sat
    unfold Ultra.product
    dsimp only
    rw [← q.map_term,← q.map_term,(U.agreement B).mkQ_eq_mkQ]
    apply iff_of_eq
    apply congrArg U.mem
    funext i
    unfold s
    rw [← (Algebra.proj B i).map_term,← (Algebra.proj B i).map_term]
    rfl
  have aux (L : List (Eqn S c.n)) (a : ∀ e ∈ L, Sat (U.product B) (q.toFun ∘ r) e) :
      U.mem (fun i => ∀ e ∈ L, Sat (B i) (s i) e) := by
    induction L with
    | nil => exact U.up U.full fun _ _ _ he => by simp at he
    | cons e L ih =>
      apply U.up (U.both ((eq e).mp (a e (by simp))) (ih (fun t ht => a t (by simp [ht]))))
      intro i hi t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hi.1
      · exact hi.2 t ht
  exact (eq _).mpr (U.up (aux _ h) fun i hi => l _ (k i) _ hi)

structure Row (A : Alg S) where
  n : Nat
  op : S n
  args : Fin n → A

variable {A : Alg S}
def Row.out (w : Row A) := @Ops.act S A A.model.ops _ w.op w.args
def Row.support (w : Row A) := w.out :: List.ofFn w.args
def Row.code (w : Row A) {m} (e : A → Fin m) : Eqn S m :=
  (.var (e w.out), .app w.op fun j => .var (e (w.args j)))
def Row.Respects (w : Row A) (B : Alg S) (f : A → B) :=
  f w.out = @Ops.act S B B.model.ops _ w.op (f ∘ w.args)

theorem localMap {K : ClassOf S} (h : ModelsOf (Laws K) A) (x y : A) (ne : x ≠ y)
    (L : List (Row A)) : ∃ B, K B ∧ ∃ f : A → B, f x ≠ f y ∧ ∀ w ∈ L, w.Respects B f := by
  obtain ⟨m,e,d,hde⟩ := TermOn.finiteCodes (x :: y :: L.flatMap Row.support)
  let c : Clause S := ⟨m,L.map (fun w => w.code e),.var (e x),.var (e y)⟩
  apply Classical.byContradiction
  intro no
  have law : Laws K c := by
    intro B k r a
    exact Classical.byContradiction fun bad =>
      no ⟨B,k,r ∘ e,bad,fun w hw => a _ (List.mem_map.mpr ⟨w,hw,rfl⟩)⟩
  have a : ∀ t ∈ c.assumptions, Sat A d t := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    have fixw (z) (hz : z ∈ w.support) := hde z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨w,hw,hz⟩)))
    change d (e w.out) = @Ops.act S A A.model.ops _ w.op (fun j => d (e (w.args j)))
    rw [fixw _ (by simp [Row.support])]
    exact congrArg (@Ops.act S A A.model.ops _ w.op) (funext fun j =>
      (fixw _ (by simp [Row.support,List.mem_ofFn])).symm)
  have z : d (e x) = d (e y) := h c law d a
  exact ne ((hde x (by simp)).symm.trans (z.trans (hde y (by simp))))

def cones (X : Type u) : IndexFilter (List X) where
  mem p := ∃ L, ∀ M, L ⊆ M → p M
  full := ⟨[],fun _ _ => trivial⟩
  up := by
    rintro _ _ ⟨L,h⟩ g
    exact ⟨L,fun M k => g M (h M k)⟩
  both := by
    rintro _ _ ⟨L,h⟩ ⟨N,g⟩
    exact ⟨L ++ N,fun M k => ⟨h M (fun _ a => k (List.mem_append_left _ a)),
      g M (fun _ a => k (List.mem_append_right _ a))⟩⟩

theorem separatesUltra {K : ClassOf S} (h : ModelsOf (Laws K) A) : Separates (ℙᵤ K) A := by
  intro x y ne
  obtain ⟨U,hu⟩ := (cones (Row A)).extend (by rintro ⟨L,a⟩; exact a L (by intro _ k; exact k))
  obtain ⟨B,b⟩ := Classical.skolem.mp (localMap h x y ne)
  obtain ⟨r,a⟩ := Classical.skolem.mp (fun L => (b L).2)
  let q := (U.agreement B).mkQ
  let g := fun z : A => fun L => r L z
  refine ⟨U.product B,⟨_,B,U,fun L => (b L).1,rfl⟩,⟨q.toFun ∘ g,?_⟩,?_⟩
  · intro n op t
    apply Eq.trans _ (q.map_op op (g ∘ t))
    apply (U.agreement B).mkQ_eq_mkQ.mpr
    let w : Row A := ⟨n,op,t⟩
    exact hu _ ⟨[w],fun L hl => (a L).2 w (hl (by simp))⟩
  · intro eq
    obtain ⟨L,k⟩ := U.witness ((U.agreement B).mkQ_eq_mkQ.mp eq)
    exact (a L).1 k

theorem generated (K : ClassOf S) : ℚ K = ModelsOf (Laws K) := by
  funext A
  exact propext ⟨fun k _ l => separated (sub_product_iff.mp k) (ultraproduct l),
    fun h => sub_product_iff.mpr (separatesUltra h)⟩

theorem fixed (K : ClassOf S) : ℚ K = K ↔ ∃ T, K = ModelsOf T := by
  rw [generated]
  constructor
  · exact fun h => ⟨_,h.symm⟩
  rintro ⟨T,rfl⟩
  funext A
  exact propext ⟨fun h c t => h c (fun _ k => k c t),fun k _ l => l _ k⟩
/-- Embed an ordinary equational theory as clauses without assumptions. -/
def equations (T : Theory S) (c : Clause S) : Prop :=
  c.assumptions = [] ∧ T c.n c.goal.1 c.goal.2

theorem equations_models (T : Theory S) : ModelsOf (equations T) = Mod T := by
  funext A
  apply propext
  constructor
  · intro h
    exact @Models.mk S T A A.model.ops fun {n l r} t ρ =>
      h ⟨n,[],l,r⟩ ⟨rfl,t⟩ ρ (by simp)
  · intro h c hc ρ _
    exact @Models.holds S T A A.model.ops h _ _ _ hc.2 ρ

theorem quasi_le_variety (K : ClassOf S) {A} (h : ℚ K A) : 𝕍 K A := by
  rw [generated] at h
  rw [variety_generated,← equations_models]
  intro c hc
  apply h c
  intro B k
  have t := member_models k
  rw [← equations_models] at t
  exact t c hc

end Quasi
end Equational
