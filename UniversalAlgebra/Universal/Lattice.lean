import UniversalAlgebra.Universal.Representation
import UniversalAlgebra.Order.FactBasis

namespace UniversalAlgebra.Horn.UC
open CompleteOrder
universe s r u
variable {L : Signature.{s,r}}

def transpose (L : Signature.{s,r}) : Polarity (UniversalClause L) (Obj.{s,r,u} L) :=
  ⟨fun c A => Holds A c⟩
abbrev UniversalClass (L : Signature.{s,r}) := (incidence.{s,r,u} L).Concept
abbrev ClosedTheory (L : Signature.{s,r}) := (transpose.{s,r,u} L).Concept

def theory (K : UniversalClass L) : ClosedTheory L :=
  ⟨Laws K.mem,fun _ h A k => h A (fun _ l => l A k)⟩
def models (T : ClosedTheory L) : UniversalClass L :=
  ⟨Models T.mem,fun _ h c t => h c (fun _ k => k c t)⟩

def duality (L : Signature.{s,r}) :
    OrderDuality (UniversalClass.{s,r,u} L) (ClosedTheory.{s,r,u} L) where
  toFun := theory
  invFun := models
  left K := antisymm K.stable (fun _ k _ l => l _ k)
  right T := antisymm T.stable (fun _ t _ h => h _ t)
  order := by
    intro K J
    exact ⟨fun h _ g A k => g A (h A k),fun h A k => J.stable A fun c l => h c l A k⟩

/-- Compactness for a union of theories. Choose a violating tuple in
each countermodel, including the unique empty tuple for a nullary clause. -/
theorem finiteSupport {I : Type (max s r)} (f : I → Theory L) {c : UniversalClause L}
    (h : (transpose.{s,r,max s r u} L).cl (fun a => ∃ i, f i a) c) :
    ∃ l : List I, (transpose.{s,r,max s r u} L).cl (fun a => ∃ i ∈ l, f i a) c := by
  classical
  apply Classical.byContradiction
  intro bad
  let X := ULift.{u} I
  have ex (l : List X) : ∃ D : Obj.{s,r,max s r u} L,
      (∀ i ∈ l, Models (f i.down) D) ∧ ¬ Holds D c := by
    apply Classical.byContradiction
    intro n
    apply bad
    refine ⟨l.map ULift.down,?_⟩
    intro A g
    exact Classical.byContradiction fun z =>
      n ⟨A,fun i k a t => g a ⟨_,List.mem_map.mpr ⟨i,k,rfl⟩,t⟩,z⟩
  obtain ⟨D,k⟩ := Classical.skolem.mp ex
  obtain ⟨U,hu⟩ := (Quasi.cones X).extend (by rintro ⟨l,t⟩; exact t l (fun _ k => k))
  have m : Holds (ultra U D) c := by
    apply h (ultra U D)
    rintro a ⟨i,t⟩
    exact ultra_holds U D (hu _ ⟨[ULift.up i],fun j g =>
      (k j).1 (ULift.up i) (g (by simp)) a t⟩)
  have bases (i) : ∃ ρ : Fin c.n → D i, ¬ At c (D i) ρ :=
    Classical.not_forall.mp (k i).2
  obtain ⟨i,g⟩ := U.witness ((los_holds U D c (fun i => Classical.choose (bases i))).mp m)
  exact (k i).2 g

theorem compactness {T : Theory L} {c : UniversalClause L}
    (h : (transpose.{s,r,max s r u} L).cl T c) :
    ∃ l : List (Subtype T), (transpose.{s,r,max s r u} L).cl
      (fun a => ∃ i ∈ l, i.val = a) c := by
  apply finiteSupport (fun i : Subtype T => fun a => i.val = a)
  exact fun A k => h A fun a t => k a ⟨⟨a,t⟩,rfl⟩

def basis (L : Signature.{s,r}) :
    FactBasis (ClosedTheory.{s,r,u} L) (UniversalClause L) where
  has T := T.mem
  gen l := (transpose L).span (fun c => c ∈ l)
  order h := h
  test := Polarity.span_le _ _

theorem supports (L : Signature.{s,r}) : (basis.{s,r,max s r u} L).Supports.{_,max s r} := by
  intro I f c h
  let R := transpose.{s,r,max s r u} L
  let p := fun a => ∃ i, (f i).mem a
  have g : iSup f ≤ R.span p :=
    iSup_le fun i a t => R.ext (a := p) ⟨i,t⟩
  obtain ⟨l,k⟩ := finiteSupport (fun i => (f i).mem) (c := c) (g c h)
  refine ⟨l,fun T z => T.stable c ?_⟩
  exact R.mono (fun a ⟨i,t,e⟩ => z i t a e) k

theorem algebraic (L : Signature.{s,r}) :
    Algebraic.{_,max s r} (ClosedTheory.{s,r,max s r u} L) :=
  (basis L).algebraic (supports L)

theorem dually_algebraic (L : Signature.{s,r}) :
    DuallyAlgebraic.{_,max s r} (UniversalClass.{s,r,max s r u} L) :=
  (duality L).dual_algebraic (algebraic L)
end UniversalAlgebra.Horn.UC
