import UniversalAlgebra.Derive.Horn
import UniversalAlgebra.Structures.ResiduatedLattice

namespace UniversalAlgebra.Horn.UC
universe u

universal class Chain (X : Type u) where
  le : X → X → Prop
  refl (x : X) : le x x
  trans (x y z : X) : le x y → le y z → le x z
  antisymm (x y : X) : le x y → le y x → x = y
  total (x y : X) : le x y ∨ le y x

universal class Conservative (X : Type u) where
  mul : X → X → X
  select (x y : X) : mul x y = x ∨ mul x y = y

universal class ResiduatedChain (X : Type u) extends ResiduatedLattice X where
  total (x y : X) : meet x y = x ∨ meet y x = y

/-- Left and right projections are each conservative. Their product
chooses different arguments in different coordinates. -/
abbrev projection (b : Bool) : Conservative Bool where
  mul x y := if b then x else y
  select x y := by cases b <;> simp

theorem product_failure :
    ¬ Models Conservative.theory (pi (fun i => (projection i).toObj)) := by
  intro h
  let P := pi (fun i => (projection i).toObj)
  let x : P := fun _ => false
  let y : P := fun _ => true
  rcases (Conservative.ofObj P h).select x y with e|e
  · exact Bool.noConfusion (show true = false from congrFun e false)
  · exact Bool.noConfusion (show false = true from congrFun e true)

theorem total_order {X : Type u} (C : ResiduatedChain X) (x y : X) :
    letI := C.toResiduatedLattice
    ResiduatedLattice.le x y ∨ ResiduatedLattice.le y x :=
  C.total x y

theorem conservative_not_horn :
    ¬ ∃ T : Universal Conservative.sig,
      (Models Conservative.theory : ClassOf.{0,0,0} _) = T.Models := by
  rintro ⟨T,h⟩
  apply product_failure
  rw [h]
  let D := fun i => (projection i).toObj
  have k (i) : T.Models (D i) := by
    rw [← h]
    exact Conservative.models (projection i)
  exact ⟨fun c t => pi_holds D (fun i => (k i).1 c t),
    fun d t => avoid_sub (proj D false) ((k false).2 d t)⟩
end UniversalAlgebra.Horn.UC
