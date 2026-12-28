import UniversalAlgebra

/-! Verify that each unsupported presentation is rejected during reflection. -/

universe u

class TwoPoints (A : Type u) where
  a : A
  b : A
  different : a ≠ b

/-- error: TwoPoints.different must be an operation or a universally quantified equation -/
#guard_msgs in
derive_equational TwoPoints

class Cancellation (A : Type u) where
  op : A → A → A
  cancel (x y z : A) : op x y = op x z → y = z

/--
error: Cancellation.cancel may quantify only over carrier elements, got
  Cancellation.op x y = Cancellation.op x z
-/
#guard_msgs in
derive_equational Cancellation

opaque alien {A : Type u} : A → A := fun x => x

class ForeignTerm (A : Type u) where
  strange (x : A) : alien x = x

/--
error: cannot reflect ForeignTerm.strange. Expected a variable or an operation of this class, got
  alien x
-/
#guard_msgs in
derive_theory ForeignTerm

class FixedUniverse (A : Type) where
  only (x y : A) : x = y

/-- error: FixedUniverse requires a universe-polymorphic carrier (A : Type u) -/
#guard_msgs in
derive_theory FixedUniverse

-- Checking the absence of generated symbols also guards against partial registration.
run_cmd do
  for name in [``TwoPoints, ``Cancellation, ``ForeignTerm, ``FixedUniverse] do
    if (← Lean.getEnv).contains (name ++ `Sym) then
      throwError "a rejected class left generated declarations"
