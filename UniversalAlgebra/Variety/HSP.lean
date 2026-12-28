import UniversalAlgebra.Logic.Consequence
import UniversalAlgebra.Basic.Closure
import UniversalAlgebra.Order.Polarity

/-!
# Birkhoff's variety theorem

The finite support argument connects the original Theory syntax with Free.
The representation uses one separating coordinate per unequal pair, so the
index stays in the carrier universe even when the class is large.
-/
namespace UniversalAlgebra
universe u v
namespace TermOn
variable {S : Nat → Type u} {X : Type v} {n : Nat}

/-- A finite list containing every occurrence of a generator. -/
def support : TermOn S X → List X
  | .var x => [x]
  | .app _ ts => (List.ofFn (fun i => support (ts i))).flatMap id

def encode (e : X → Fin n) : TermOn S X → Term S n
  | .var x => .var (e x)
  | .app f ts => .app f (fun i => encode e (ts i))

theorem decode (e : X → Fin n) (d : Fin n → X) (t : TermOn S X)
    (h : ∀ x ∈ t.support, d (e x) = x) :
    (t.encode e).instantiate (var ∘ d) = t := by
  induction t with
  | var x =>
    exact congrArg var (h x (by simp [support]))
  | app f ts ih =>
    apply congrArg (app f)
    funext i
    apply ih i
    intro x hx
    rw [support] at h
    exact h x (List.mem_flatMap.mpr ⟨(ts i).support, List.mem_ofFn.mpr ⟨i,rfl⟩, hx⟩)

/-- A retraction on a finite support. For empty X use the zero context. -/
theorem finiteCodes (L : List X) :
    ∃ (m : Nat) (e : X → Fin m) (d : Fin m → X), ∀ x ∈ L, d (e x) = x := by
  classical
  by_cases h : Nonempty X
  · obtain ⟨a⟩ := h
    let M := a :: L
    have aux : ∀ x : X, ∃ i : Fin M.length, x ∈ L → M.get i = x := by
      intro x
      by_cases hx : x ∈ L
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_cons_of_mem a hx)
        exact ⟨i, fun _ => hi⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, fun p => False.elim (hx p)⟩
    obtain ⟨e, he⟩ := Classical.skolem.mp aux
    exact ⟨_, e, M.get, he⟩
  · exact ⟨0, fun x => False.elim (h ⟨x⟩), Fin.elim0, fun x => False.elim (h ⟨x⟩)⟩

/-- Both sides must use the same coding to preserve shared variables. -/
theorem finiteContext (p q : TermOn S X) :
    ∃ (m : Nat) (e : X → Fin m) (d : Fin m → X),
      (p.encode e).instantiate (var ∘ d) = p ∧
      (q.encode e).instantiate (var ∘ d) = q := by
  obtain ⟨m,e,d,h⟩ := finiteCodes (p.support ++ q.support)
  exact ⟨m,e,d,decode e d p (fun x hx => h x (List.mem_append.mpr (.inl hx))),
    decode e d q (fun x hx => h x (List.mem_append.mpr (.inr hx)))⟩
end TermOn

namespace Birkhoff
variable {S : Nat → Type u}
abbrev Alg (S : Nat → Type u) := Algebra.{u,u} (Free.noLaws S)
abbrev ClassOf (S : Nat → Type u) := Alg S → Prop

/-- Packed identities form the columns of the satisfaction polarity. -/
abbrev Identity (S : Nat → Type u) := Σ n : Nat, Term S n × Term S n
def satisfaction (S : Nat → Type u) : Horn.Polarity (Alg S) (Identity S) :=
  ⟨fun A e => ∀ ρ : Fin e.1 → A,
    @eval S e.1 _ A.model.ops ρ e.2.1 = @eval S e.1 _ A.model.ops ρ e.2.2⟩

def Mod (T : Theory S) : ClassOf S :=
  fun A => @Models S T A.carrier A.model.ops

def Id (K : ClassOf S) : Theory S :=
  fun n l r => ∀ A, K A → ∀ ρ : Fin n → A,
    @eval S n _ A.model.ops ρ l = @eval S n _ A.model.ops ρ r

def ℍ (K : ClassOf S) : ClassOf S :=
  fun A => ∃ B, K B ∧ ∃ f : Algebra.Hom B A, ∀ y, ∃ x, f x = y

def 𝕊 (K : ClassOf S) : ClassOf S :=
  fun A => ∃ B, K B ∧ ∃ f : Algebra.Hom A B, ∀ ⦃x y⦄, f x = f y → x = y

def ℙ (K : ClassOf S) : ClassOf S :=
  fun A => ∃ (I : Type u) (B : I → Alg S), (∀ i, K (B i)) ∧ A = Algebra.pi B

abbrev 𝕍 (K : ClassOf S) := ℍ (𝕊 (ℙ K))

variable {K L : ClassOf S} {A : Alg S} {T : Theory S}
theorem member_models (ha : K A) : Mod (Id K) A :=
  @Models.mk S (Id K) _ A.model.ops (fun {_ _ _} e => e A ha)

theorem galois : (∀ A, K A → Mod T A) ↔
    (∀ ⦃n l r⦄, T n l r → Id K n l r) := by
  let U : Identity S → Prop := fun e => T e.1 e.2.1 e.2.2
  have h := (satisfaction S).galois K U
  constructor
  · intro m n l r e
    exact h.mpr (fun A ha ⟨i,p,q⟩ hp => @Models.holds S T _ A.model.ops (m A ha) i p q hp) ⟨n,l,r⟩ e
  · intro m A ha
    exact @Models.mk S T _ A.model.ops (fun {n l r} e =>
      h.mp (fun ⟨i,p,q⟩ hp => m hp) A ha ⟨n,l,r⟩ e)

theorem h_models (h : ℍ (Mod T) A) : Mod T A := by
  obtain ⟨B,hb,f,hf⟩ := h
  exact @Models.of_surjective S T _ _ B.model.ops A.model.ops hb f.toFun f.map_op hf

theorem s_models (h : 𝕊 (Mod T) A) : Mod T A := by
  obtain ⟨B,hb,f,hf⟩ := h
  exact @Models.of_injective S T _ _ A.model.ops B.model.ops hb f.toFun f.map_op hf

theorem p_models (h : ℙ (Mod T) A) : Mod T A := by
  obtain ⟨I,B,hb,rfl⟩ := h
  exact @piModels S T I (fun i => (B i).carrier) (fun i => (B i).model.ops) hb

/-- Preservation in a single ℍ-𝕊-ℙ step. -/
theorem preserve (inc : ∀ B, K B → Mod T B) (h : 𝕍 K A) : Mod T A := by
  obtain ⟨C,⟨D,⟨I,B,hb,rfl⟩,j,hj⟩,f,hf⟩ := h
  exact h_models ⟨C, s_models ⟨_, p_models ⟨I,B,fun i => inc _ (hb i),rfl⟩,
    j,hj⟩,f,hf⟩

/-- The relatively free algebra, viewed in the bare signature. -/
def relativelyFree (K : ClassOf S) (X : Type u) : Alg S :=
  ⟨Free (Id K) X, Free.raw (Free.model (Id K) X).ops⟩

def asModel (ha : Mod T A) : Model T A := ⟨A.model.ops, ha⟩

variable {X : Type u}

/-- The common kernel of the K-valuations is exactly provable equality. -/
theorem kernel_iff {X : Type v} (K : ClassOf S) (p q : TermOn S X) :
    Derives (Id K) p q ↔ ∀ B, K B → ∀ ρ : X → B,
      @TermOn.eval S X _ B.model.ops ρ p = @TermOn.eval S X _ B.model.ops ρ q := by
  constructor
  · exact fun h B hb ρ => h.sound (asModel (member_models hb)) ρ
  · intro h
    obtain ⟨m,e,d,hp,hq⟩ := TermOn.finiteContext p q
    have law : Id K m (p.encode e) (q.encode e) := by
      intro B hb ρ
      letI := B.model.ops
      have ev (t : TermOn S X) :
          TermOn.eval (ρ ∘ e) t = eval ρ (t.encode e) := by
        induction t with
        | var => rfl
        | app f ts ih => exact congrArg (Ops.act f) (funext ih)
      exact (ev p).symm.trans ((h B hb (ρ ∘ e)).trans (ev q))
    have proof := Derives.axiom_ law (TermOn.var ∘ d)
    rw [hp,hq] at proof
    exact proof

def Separates (K : ClassOf S) (A : Alg S) : Prop :=
  ∀ x y : A, x ≠ y → ∃ B, K B ∧ ∃ f : Algebra.Hom A B, f x ≠ f y

theorem free_separates (K : ClassOf S) (X : Type u) :
    Separates K (relativelyFree K X) := by
  intro x y ne
  obtain ⟨p,rfl⟩ := Free.ofTerm_surjective (Id K) x
  obtain ⟨q,rfl⟩ := Free.ofTerm_surjective (Id K) y
  apply Classical.byContradiction
  intro h
  apply ne
  apply (Free.ofTerm_eq (Id K)).mpr
  apply (kernel_iff K p q).mpr
  intro B hb ρ
  let g := Free.lift (asModel (member_models hb)) ρ
  exact Classical.byContradiction fun he => h ⟨B,hb,⟨g.toFun,g.map_op⟩,he⟩

/-- Choose only a small family, even if K is a proper class relative to u.
For a subsingleton the family is empty. -/
theorem sub_product_iff : 𝕊 (ℙ K) A ↔ Separates K A := by
  constructor
  · rintro ⟨D,⟨I,B,hb,rfl⟩,f,hf⟩ x y ne
    apply Classical.byContradiction
    intro h
    apply ne
    apply hf
    funext i
    exact Classical.byContradiction fun he =>
      h ⟨B i,hb i,(Algebra.proj B i).comp f,he⟩
  · intro sep
    let I := {p : A.carrier × A.carrier // p.1 ≠ p.2}
    have aux : ∀ i : I, ∃ B, K B ∧ ∃ f : Algebra.Hom A B,
        f i.val.1 ≠ f i.val.2 := fun i => sep _ _ i.property
    obtain ⟨B,hb⟩ := Classical.skolem.mp aux
    obtain ⟨f,hf⟩ := Classical.skolem.mp (fun i => (hb i).2)
    refine ⟨_,⟨I,B,fun i => (hb i).1,rfl⟩,Algebra.lift f,?_⟩
    intro x y h
    exact Classical.byContradiction fun ne =>
      hf ⟨(x,y),ne⟩ (congrFun h ⟨(x,y),ne⟩)

theorem free_in_SP (K : ClassOf S) (X : Type u) :
    𝕊 (ℙ K) (relativelyFree K X) :=
  sub_product_iff.mpr (free_separates K X)

/-- The generator assignment is the identity on the underlying carrier. -/
theorem representation (ha : Mod (Id K) A) : 𝕍 K A := by
  let g := Free.lift (asModel ha) (id : A.carrier → A.carrier)
  exact ⟨_,free_in_SP K A.carrier,⟨g.toFun,g.map_op⟩,fun y => ⟨Free.gen (Id K) y,rfl⟩⟩

theorem hsp_iff : 𝕍 K A ↔ Mod (Id K) A :=
  ⟨preserve (fun _ => member_models), representation⟩

theorem hsp (K : ClassOf S) : 𝕍 K = Mod (Id K) :=
  funext fun _ => propext hsp_iff

/-! ## Varieties and generated classes -/

def Stable (K : ClassOf S) : Prop :=
  (∀ B, ℍ K B → K B) ∧ (∀ B, 𝕊 K B → K B) ∧ (∀ B, ℙ K B → K B)

theorem models_stable (T : Theory S) : Stable (Mod T) :=
  ⟨fun _ => h_models, fun _ => s_models, fun _ => p_models⟩

theorem extensive (ha : K A) : 𝕍 K A := representation (member_models ha)

theorem least (hl : Stable L) (inc : ∀ B, K B → L B) (ha : 𝕍 K A) : L A := by
  obtain ⟨C,⟨D,⟨I,B,hb,rfl⟩,j,hj⟩,f,hf⟩ := ha
  exact hl.1 _ ⟨C, hl.2.1 _ ⟨_, hl.2.2 _ ⟨I,B,fun i => inc _ (hb i),rfl⟩,
    j,hj⟩,f,hf⟩

theorem stable_hsp (K : ClassOf S) : Stable (𝕍 K) := by
  rw [hsp]
  exact models_stable _

theorem monotone (inc : ∀ B, K B → L B) (ha : 𝕍 K A) : 𝕍 L A :=
  least (stable_hsp L) (fun B hb => extensive (inc B hb)) ha

theorem fixed (hk : Stable K) : 𝕍 K = K :=
  funext fun _ => propext ⟨least hk (fun _ h => h), extensive⟩

theorem idempotent (K : ClassOf S) : 𝕍 (𝕍 K) = 𝕍 K :=
  fixed (stable_hsp K)

/-- Birkhoff's variety theorem in its closure formulation. -/
theorem variety_iff : (∃ T : Theory S, K = Mod T) ↔ Stable K := by
  constructor
  · rintro ⟨T,rfl⟩
    exact models_stable T
  · intro hk
    exact ⟨Id K, (fixed hk).symm.trans (hsp K)⟩

theorem same_identities (K : ClassOf S) : Id (𝕍 K) = Id K := by
  funext n l r
  apply propext
  constructor
  · exact fun h B hb => h B (extensive hb)
  · intro e B hb
    exact @Models.holds S (Id K) _ B.model.ops (hsp_iff.mp hb) n l r e

theorem generated_eq_iff : 𝕍 K = 𝕍 L ↔ Id K = Id L := by
  constructor
  · intro h
    rw [← same_identities K, h, same_identities]
  · intro h
    rw [hsp, hsp, h]

/-- Link the semantic class operator to the earlier proof calculus. -/
theorem identities_models (T : Theory S) : Id (Mod T) = Theory.closure T := by
  funext n l r
  apply propext
  rw [Theory.closure_iff]
  exact ⟨fun h {_} a => h ⟨_, Free.raw a.ops⟩ a.laws,
    fun h _ hb => h (asModel hb)⟩

theorem identities_closed (K : ClassOf S) : Theory.closure (Id K) = Id K := by
  rw [← identities_models, ← hsp, same_identities]

/-- One generator algebra suffices precisely when its powers suffice. -/
theorem single_generator (B A : Alg S) :
    Mod (Id (fun C => C = B)) A ↔
    ∃ (I : Type u) (D : Alg S),
      (∃ j : Algebra.Hom D (Algebra.pi (fun _ : I => B)),
        ∀ ⦃x y⦄, j x = j y → x = y) ∧
      ∃ f : Algebra.Hom D A, ∀ y, ∃ x, f x = y := by
  rw [← hsp_iff]
  constructor
  · rintro ⟨D,⟨E,⟨I,C,hc,rfl⟩,j,hj⟩,hf⟩
    have e : C = fun _ => B := funext hc
    subst C
    exact ⟨I,D,⟨j,hj⟩,hf⟩
  · rintro ⟨I,D,⟨j,hj⟩,hf⟩
    exact ⟨D,⟨_,⟨I,fun _ => B,fun _ => rfl,rfl⟩,j,hj⟩,hf⟩

/-- Free T-algebras of all finite ranks, including rank zero. -/
def finiteFree (T : Theory S) : ClassOf S := fun B =>
  ∃ n : Nat, B = (⟨Free T (ULift.{u} (Fin n)),
    Free.raw (Free.model T (ULift.{u} (Fin n))).ops⟩ : Alg S)

/-- To test an n-variable law it suffices to use the n free generators. -/
theorem finiteFree_generates (T : Theory S) : 𝕍 (finiteFree T) = Mod T := by
  funext B
  apply propext
  constructor
  · apply preserve
    rintro D ⟨n,rfl⟩
    exact (Free.model T (ULift.{u} (Fin n))).laws
  · intro hb
    apply representation
    refine @Models.mk S _ _ B.model.ops ?_
    intro n l r law ρ
    let X := ULift.{u} (Fin n)
    let F : Alg S := ⟨Free T X, Free.raw (Free.model T X).ops⟩
    let σ : Fin n → Free T X := fun i => Free.gen T (ULift.up i)
    let f := Free.lift (asModel hb) (fun i : X => ρ i.down)
    exact (f.map_term σ l).symm.trans
      ((congrArg f.toFun (law F ⟨n,rfl⟩ σ)).trans (f.map_term σ r))

end Birkhoff
end UniversalAlgebra
