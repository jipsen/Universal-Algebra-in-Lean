import UniversalAlgebra.Finite.Fast

namespace Tests.Quasi
open UniversalAlgebra UniversalAlgebra.Search UniversalAlgebra.Birkhoff UniversalAlgebra.Quasi
inductive Sig : Nat → Type
  | c : Sig 0
  | d : Sig 0

abbrev ops {n} (a b : Fin n) : Ops Sig (Fin n) where
  act op _ := match op with
    | .c => a
    | .d => b

def tab {n} (a b : Fin n) : Table Sig :=
  ⟨⟨Fin n,Free.raw (ops a b)⟩,Enum.fin n,inferInstanceAs (DecidableEq (Fin n))⟩

def big := tab (0 : Fin 3) 1
def small := tab (0 : Fin 2) 0
def law : Clause Sig := ⟨2,[(.app .c Fin.elim0,.app .d Fin.elim0)],.var 0,.var 1⟩
def K : ClassOf Sig := fun A => Holds A law

theorem source : K big.alg := by
  letI := big.clauseTest law
  exact of_decide_eq_true (p := Holds big.alg law) (by decide)

theorem target : ¬ K small.alg := by
  letI := small.clauseTest law
  exact of_decide_eq_false (p := Holds small.alg law) (by decide)

theorem image : ℍ K small.alg := by
  let f : Fin 3 → Fin 2 := fun x => if x = 2 then 1 else 0
  refine ⟨big.alg,source,⟨f,?_⟩,?_⟩
  · intro n op a
    cases op <;> rfl
  · change ∀ y : Fin 2, ∃ x : Fin 3, f x = y
    decide

theorem failure : ℍ K ≠ K := fun e => target (e ▸ image)

def alphabet : Enum (Σ n, Sig n) := ⟨[⟨0,.c⟩,⟨0,.d⟩],by rintro ⟨_,op⟩; cases op <;> simp⟩
def checks := symbols alphabet
#guard (big.canonical checks).length == 5
#guard @decide _ (big.quasiTest alphabet [big])
#guard !(@decide _ (small.quasiTest alphabet [big]))
#guard !(@decide _ (big.quasiTest alphabet []))
#guard @decide _ ((tab (0 : Fin 1) 0).quasiTest alphabet [])
#guard (big.canonical checks).length == (big.partitions checks).length
#guard (Partition.labels (List.range 6)).length == 203
end Tests.Quasi
