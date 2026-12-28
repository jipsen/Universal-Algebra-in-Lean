import UniversalAlgebra.Horn.Representation

namespace UniversalAlgebra.Horn
universe u
variable {X : Type u}

/-- A nucleus on a possibly noncommutative residuated ordered monoid. -/
structure Nucleus (P : ResiduatedPomonoid X) where
  j : X → X
  ext : ∀ x, P.le x (j x)
  mono : ∀ {x y}, P.le x y → P.le (j x) (j y)
  idem : ∀ x, j (j x) = j x
  law : ∀ x y, P.le (P.mul (j x) (j y)) (j (P.mul x y))

structure Conucleus (P : ResiduatedPomonoid X) where
  k : X → X
  defl : ∀ x, P.le (k x) x
  mono : ∀ {x y}, P.le x y → P.le (k x) (k y)
  idem : ∀ x, k (k x) = k x
  law : ∀ x y, P.le (P.mul (k x) (k y)) (k (P.mul x y))
  unit : k P.unit = P.unit

variable {P : ResiduatedPomonoid X}

namespace Nucleus
variable (J : Nucleus P)
abbrev Fix := {x // J.j x = x}
def close (x : X) : J.Fix := ⟨_,J.idem x⟩
theorem adj (x : X) (y : J.Fix) : P.le (J.j x) y.val ↔ P.le x y.val :=
  ⟨P.trans _ _ _ (J.ext _),fun h => (show P.le (J.j x) y.val by
    have k := J.mono h
    rw [y.property] at k
    exact k)⟩

theorem absorbL (x y : X) : J.j (P.mul (J.j x) y) = J.j (P.mul x y) :=
  P.antisymm _ _
    ((J.adj _ (J.close _)).mpr (P.trans _ _ _ (P.monoL _ _ _ (J.ext y)) (J.law _ _)))
    (J.mono (P.monoR _ _ _ (J.ext x)))
theorem absorbR (x y : X) : J.j (P.mul x (J.j y)) = J.j (P.mul x y) :=
  P.antisymm _ _
    ((J.adj _ (J.close _)).mpr (P.trans _ _ _ (P.monoR _ _ _ (J.ext x)) (J.law _ _)))
    (J.mono (P.monoL _ _ _ (J.ext y)))

theorem leftFixed (x : X) (z : J.Fix) : J.j (P.ldiv x z.val) = P.ldiv x z.val := by
  apply P.antisymm _ _ _ (J.ext _)
  apply P.l₁
  apply (J.adj _ z).mp
  rw [J.absorbR]
  exact (J.adj _ z).mpr (P.l₂ _ _ _ (P.refl _))
theorem rightFixed (z : J.Fix) (y : X) : J.j (P.rdiv z.val y) = P.rdiv z.val y := by
  apply P.antisymm _ _ _ (J.ext _)
  apply P.r₁
  apply (J.adj _ z).mp
  rw [J.absorbL]
  exact (J.adj _ z).mpr (P.r₂ _ _ _ (P.refl _))

abbrev fixed : ResiduatedPomonoid J.Fix where
  unit := J.close P.unit
  mul a b := J.close (P.mul a.val b.val)
  le a b := P.le a.val b.val
  refl _ := P.refl _
  trans _ _ _ := P.trans _ _ _
  antisymm _ _ h k := Subtype.ext (P.antisymm _ _ h k)
  assoc _ _ _ := Subtype.ext ((J.absorbL _ _).trans
    ((congrArg J.j (P.assoc _ _ _)).trans (J.absorbR _ _).symm))
  left a := Subtype.ext ((J.absorbL _ _).trans ((congrArg J.j (P.left _)).trans a.property))
  right a := Subtype.ext ((J.absorbR _ _).trans ((congrArg J.j (P.right _)).trans a.property))
  monoL _ _ _ h := J.mono (P.monoL _ _ _ h)
  monoR _ _ _ h := J.mono (P.monoR _ _ _ h)
  ldiv x z := ⟨_,J.leftFixed x.val z⟩
  rdiv z y := ⟨_,J.rightFixed z y.val⟩
  l₁ _ _ z h := P.l₁ _ _ _ ((J.adj _ z).mp h)
  l₂ _ _ z h := (J.adj _ z).mpr (P.l₂ _ _ _ h)
  r₁ _ _ z h := P.r₁ _ _ _ ((J.adj _ z).mp h)
  r₂ _ _ z h := (J.adj _ z).mpr (P.r₂ _ _ _ h)
end Nucleus

namespace Conucleus
variable (K : Conucleus P)
abbrev Fix := {x // K.k x = x}
theorem adj (x : K.Fix) (y : X) : P.le x.val (K.k y) ↔ P.le x.val y := by
  refine ⟨fun h => P.trans _ _ _ h (K.defl _),fun h => ?_⟩
  have k := K.mono h
  rw [x.property] at k
  exact k
theorem product (x y : K.Fix) : K.k (P.mul x.val y.val) = P.mul x.val y.val := by
  apply P.antisymm _ _ (K.defl _)
  have h := K.law x.val y.val
  rwa [x.property,y.property] at h

abbrev fixed : ResiduatedPomonoid K.Fix where
  unit := ⟨_,K.unit⟩
  mul a b := ⟨_,K.product a b⟩
  le a b := P.le a.val b.val
  refl _ := P.refl _
  trans _ _ _ := P.trans _ _ _
  antisymm _ _ h k := Subtype.ext (P.antisymm _ _ h k)
  assoc _ _ _ := Subtype.ext (P.assoc _ _ _)
  left _ := Subtype.ext (P.left _)
  right _ := Subtype.ext (P.right _)
  monoL _ _ _ := P.monoL _ _ _
  monoR _ _ _ := P.monoR _ _ _
  ldiv x z := ⟨_,K.idem (P.ldiv x.val z.val)⟩
  rdiv z y := ⟨_,K.idem (P.rdiv z.val y.val)⟩
  l₁ _ y _ h := (K.adj y _).mpr (P.l₁ _ _ _ h)
  l₂ _ y _ h := P.l₂ _ _ _ ((K.adj y _).mp h)
  r₁ x _ _ h := (K.adj x _).mpr (P.r₁ _ _ _ h)
  r₂ x _ _ h := P.r₂ _ _ _ ((K.adj x _).mp h)
end Conucleus

namespace CompleteRL
open CompleteOrder
variable [LE X] [CompleteOrder X]
theorem lowerEq {a b : X} : meet a b = a ↔ a ≤ b :=
  ⟨fun e =>
    (by have h := (le_meet.mp (refl (meet a b))).2; rwa [e] at h),
    fun h => antisymm (le_meet.mp (refl _)).1 (le_meet.mpr ⟨refl _,h⟩)⟩
theorem test {x y : X} (h : ∀ z, z ≤ x ↔ z ≤ y) : x = y :=
  antisymm ((h x).mp (refl _)) ((h y).mpr (refl _))
theorem dual {x y : X} (h : ∀ z, x ≤ z ↔ y ≤ z) : x = y :=
  antisymm ((h y).mpr (refl _)) ((h x).mp (refl _))

abbrev make (M : ResiduatedPomonoid X) (e : ∀ x y, M.le x y ↔ x ≤ y) :
    ResiduatedLattice X where
  meet := meet
  join := join
  mul := M.mul
  unit := M.unit
  ldiv := M.ldiv
  rdiv := M.rdiv
  meet_idem _ := lowerEq.mpr (refl _)
  join_idem _ := dual fun z => by rw [join_le]; exact ⟨And.left,fun h => ⟨h,h⟩⟩
  meet_comm _ _ := test fun z => by rw [le_meet,le_meet,and_comm]
  join_comm _ _ := dual fun z => by rw [join_le,join_le,and_comm]
  meet_assoc _ _ _ := test fun z => by simp only [le_meet,and_assoc]
  join_assoc _ _ _ := dual fun z => by simp only [join_le,and_assoc]
  meet_absorb _ _ := lowerEq.mpr (join_le.mp (refl _)).1
  join_absorb _ _ := antisymm (join_le.mpr ⟨refl _,(le_meet.mp (refl _)).1⟩) (join_le.mp (refl _)).1
  mul_assoc := M.assoc
  unit_mul := M.left
  mul_unit := M.right
  mul_mono₁ _ _ _ := lowerEq.mpr ((e _ _).mp (M.monoR _ _ _ ((e _ _).mpr (le_meet.mp (refl _)).2)))
  mul_mono₂ _ _ _ := lowerEq.mpr ((e _ _).mp (M.monoL _ _ _ ((e _ _).mpr (le_meet.mp (refl _)).2)))
  ldiv_unit _ _ := lowerEq.mpr ((e _ _).mp (M.l₁ _ _ _ (M.refl _)))
  rdiv_unit _ _ := lowerEq.mpr ((e _ _).mp (M.r₁ _ _ _ (M.refl _)))
  ldiv_eval _ _ := lowerEq.mpr ((e _ _).mp (M.l₂ _ _ _ (M.refl _)))
  rdiv_eval _ _ := lowerEq.mpr ((e _ _).mp (M.r₂ _ _ _ (M.refl _)))
  ldiv_mono _ _ _ := lowerEq.mpr ((e _ _).mp (M.l₁ _ _ _ (M.trans _ _ _
    (M.l₂ _ _ _ (M.refl _)) ((e _ _).mpr (le_meet.mp (refl _)).2))))
  rdiv_mono _ _ _ := lowerEq.mpr ((e _ _).mp (M.r₁ _ _ _ (M.trans _ _ _
    (M.r₂ _ _ _ (M.refl _)) ((e _ _).mpr (le_meet.mp (refl _)).2))))
end CompleteRL
end UniversalAlgebra.Horn
