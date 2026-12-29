import UniversalAlgebra.Quasivariety.QuasiTheory
import UniversalAlgebra.Relative.RelativeSI
import UniversalAlgebra.Finite.Fast

namespace UniversalAlgebra.Quasi
open Search Birkhoff CompleteOrder
universe u
variable {S : Nat → Type u} {T : Clause S → Prop}

def picks {X : Type u} : List X → List (List X)
  | [] => [[]]
  | x::L => let M := picks L; M ++ M.map (x :: ·)

theorem picks_sub {X : Type u} {L M : List X} (h : M ∈ picks L) : M ⊆ L := by
  induction L generalizing M with
  | nil => simp [picks] at h; simp [h]
  | cons x L ih =>
    rcases List.mem_append.mp h with g|g
    · exact fun _ k => List.mem_cons_of_mem _ (ih g k)
    obtain ⟨N,k,rfl⟩ := List.mem_map.mp g
    exact List.cons_subset_cons _ (ih k)

theorem filter_pick {X : Type u} (L : List X) (p : X → Bool) : L.filter p ∈ picks L := by
  induction L with
  | nil => simp [picks]
  | cons x L ih =>
    simp only [List.filter_cons,picks]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

def bit (ops : Enum (Σ n, S n)) (M : List (Table S)) (D : Table S) :=
  @decide _ (D.quasiTest ops M)

theorem bit_spec (ops : Enum (Σ n, S n)) (M : List (Table S)) (D : Table S) :
    bit ops M D = true ↔ ModelsOf (Laws (family M)) D.alg := by
  letI := D.quasiTest ops M
  rw [← generated]
  exact decide_eq_true_iff

def masks (ops : Enum (Σ n, S n)) (L : List (Table S)) :=
  Enum.nub ((picks L).map fun M => L.map (bit ops M))

theorem nodup (ops : Enum (Σ n, S n)) (L : List (Table S)) :
    (masks ops L).Nodup := Enum.nodup_nub _

def Trace (L : List (Table S)) (m : List Bool) (U : SubQ T) :=
  ∃ p : Table S → Bool, m = L.map p ∧ ∀ D ∈ L, p D = true ↔ U.members D.alg

theorem masks_iff (ops : Enum (Σ n, S n)) (L : List (Table S))
    (base : ∀ D ∈ L, ModelsOf T D.alg) (m : List Bool) :
    m ∈ masks ops L ↔ ∃ U : SubQ T, Trace L m U := by
  rw [masks,Enum.mem_nub]
  constructor
  · intro h
    obtain ⟨M,k,rfl⟩ := List.mem_map.mp h
    have b : ∀ A, family M A → ModelsOf T A := by
      rintro _ ⟨D,t,rfl⟩
      exact base D (picks_sub k t)
    exact ⟨SubQ.span _ b,bit ops M,rfl,fun D _ => bit_spec ops M D⟩
  rintro ⟨U,p,rfl,g⟩
  let M := L.filter p
  refine List.mem_map.mpr ⟨M,filter_pick _ _,List.map_inj_left.mpr ?_⟩
  intro D h
  apply Bool.eq_iff_iff.mpr
  rw [bit_spec,g D h]
  constructor
  · intro a
    apply U.closed
    intro c l
    apply a c
    rintro _ ⟨E,k,rfl⟩
    obtain ⟨t,z⟩ := List.mem_filter.mp k
    exact l _ ((g E t).mp z)
  · intro a c l
    exact l _ ⟨D,List.mem_filter.mpr ⟨h,(g D h).mpr a⟩,rfl⟩

/-- A sufficient catalogue condition for computing the entire lattice. -/
def CoversRSI (T : Clause S → Prop) (L : List (Table S)) :=
  ∀ U : SubQ T, ∀ A, U.members A → RelativelySubdirectlyIrreducible (Laws U.members) A →
    ∃ D ∈ L, Same A D.alg

theorem transfer {U : SubQ T} {A B} (h : U.members A) (s : Same A B) : U.members B := by
  obtain ⟨e⟩ := s
  apply U.closed
  intro c l
  exact separated (K := U.members) (fun x y ne => ⟨A,h,e.inv,fun k =>
    ne ((e.hom_inv_apply x).symm.trans ((congrArg e.hom.toFun k).trans (e.hom_inv_apply y)))⟩) l

theorem trace_order {L : List (Table S)} (cov : CoversRSI T L) (U V : SubQ T) :
    U ≤ V ↔ ∀ D ∈ L, U.members D.alg → V.members D.alg := by
  refine ⟨fun h D _ => h D.alg,?_⟩
  intro h A a
  have g : 𝕊𝔻 (points (Laws U.members)) A := by
    rw [representation]
    exact fun _ l => l A a
  apply V.closed
  intro c l
  apply separated (sub_product_iff.mp (sd_sub_product g))
  intro B b
  have k := U.closed B b.1
  obtain ⟨D,t,s⟩ := cov U B k b.2
  exact l B (transfer (h D t (transfer k s)) s.symm)

theorem trace_unique {L : List (Table S)} (cov : CoversRSI T L) {U V : SubQ T}
    {m} (u : Trace L m U) (v : Trace L m V) : U = V := by
  obtain ⟨p,rfl,h⟩ := u
  obtain ⟨q,e,k⟩ := v
  have g (D) (t : D ∈ L) : U.members D.alg ↔ V.members D.alg := by
    rw [← h D t,← k D t,List.map_inj_left.mp e D t]
  exact antisymm ((trace_order cov U V).mpr fun D t => (g D t).mp)
    ((trace_order cov V U).mpr fun D t => (g D t).mpr)

/-- Relative congruences for a finitely generated quasivariety. -/
def relatives (ops : Enum (Σ n, S n)) (L : List (Table S)) (D : Table S) :
    Enum (Rel (Laws (family L)) D.alg) := by
  let P := fun b : D.Block => Fires (Laws (family L)) D.alg (D.con b).r
  letI : DecidablePred P := fun b =>
    @decidable_of_iff _ (ℚ (family L) (D.quotient b).alg) (by
      rw [generated]
      exact quotient_iff (D.con b)) ((D.quotient b).quasiTest ops L)
  let raw := D.canonical (symbols ops)
  let good := (raw.filter fun b => decide (P b)).attachWith P
    (fun _ t => of_decide_eq_true (List.mem_filter.mp t).2)
  refine ⟨good.map (fun b => ⟨D.con b.val,b.property⟩),?_⟩
  rintro ⟨d,r⟩
  obtain ⟨b,k,rfl⟩ := D.canonical_cover (symbols ops) d
  exact List.mem_map.mpr ⟨⟨b,r⟩, (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨k,decide_eq_true (p := P b) r⟩),rfl⟩
end UniversalAlgebra.Quasi
