import UniversalAlgebra.Basic.Core

/-!
# The class–model correspondence

A representation packages two inverse maps for each carrier. The generated
proofs refer to the specific class projections and the specific reflected laws.
No instance from models back to classes is registered, avoiding search cycles.
-/

namespace UniversalAlgebra
universe s u v
variable {S : Nat → Type s} {T : Theory S} {A : Type u}

structure Representation (C : Type u → Sort v) {S : Nat → Type s} (T : Theory S) where
  toModel : {A : Type u} → C A → Model T A
  ofModel : {A : Type u} → Model T A → C A
  of_to : ∀ {A : Type u} (c : C A), ofModel (toModel c) = c
  to_of : ∀ {A : Type u} (M : Model T A), toModel (ofModel M) = M

theorem Model.ext {a b : Model T A}
    (eq : ∀ {n} (f : S n) (xs : Fin n → A),
      @Ops.act S A a.ops n f xs = @Ops.act S A b.ops n f xs) : a = b := by
  cases a with | mk oa ha =>
  cases b with | mk ob hb =>
  have h : oa = ob := by
    cases oa
    cases ob
    congr
    funext n f xs
    exact eq f xs
  cases h
  rfl

/-- A tuple builder whose projections reduce definitionally at numerals. -/
def nil : Fin 0 → A := Fin.elim0
def cons {n : Nat} (x : A) (xs : Fin n → A) : Fin (n+1) → A := Fin.cases x xs

theorem nil_ext (ys : Fin 0 → A) : nil = ys := funext fun i => nomatch i
theorem cons_ext {n : Nat} {x : A} {xs : Fin n → A} {ys : Fin (n+1) → A}
    (h : x = ys 0) (t : xs = fun j => ys j.succ) : cons x xs = ys := by
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact congrFun t j

variable {m n : Nat} [Ops S A] (ρ : Fin m → A)

theorem eval_nil :
    (fun i => eval ρ ((nil : Fin 0 → Term S m) i)) = nil := (nil_ext _).symm

theorem eval_cons (t : Term S m) (ts : Fin n → Term S m) :
    (fun i => eval ρ (cons t ts i)) = cons (eval ρ t) (fun i => eval ρ (ts i)) := by
  funext i
  cases i using Fin.cases <;> rfl

end UniversalAlgebra
