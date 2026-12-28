import UniversalAlgebra
open UniversalAlgebra UniversalAlgebra.CompleteOrder UniversalAlgebra.Birkhoff
universe u
variable {S : Nat → Type u} (V : Variety S)

example (W : Subvariety V) : Subvariety.ofCon W.con = W := Subvariety.left W
example (c : V.relativeCon) : (Subvariety.ofCon c).con = c := Subvariety.right c
example (c d : V.relativeCon) :
    c ≤ d ↔ ∃ e, c.pull e = d := c.correspondence (InvCon.free_lifts c) d
example (c : V.relativeCon) : Compact.{u,u} c ↔ (Subvariety.ofCon c).FiniteBasis :=
  Subvariety.con_compact_iff c
example (W : Subvariety V) : CoCompact.{u+1,u+1} W ↔ W.FiniteBasis :=
  Subvariety.coCompact_iff.{u,u+1} W
example (T : EqTheory S) : Compact.{u,u} T ↔ T.FiniteBasis := EqTheory.compact_iff
example : CoCompact.{u+1,u+1} V ↔ V.FiniteBasis := Variety.coCompact_iff.{u,u+1} V

/-- No extra axioms are needed to define the whole base inside itself. -/
example : (⊤ : Subvariety V).FiniteBasis := by
  refine ⟨[],antisymm (le_top _) ?_⟩
  exact Subvariety.below_fragment _ _

/-- The trivial variety is defined by x = y, including signatures with constants. -/
example : (⊥ : Variety S).FiniteBasis := by
  let T := (⊥ : Variety S).theory
  have h : T.laws 2 (.var 0) (.var 1) :=
    fun A ha ρ => (Variety.bot_mem A).mp ha _ _
  let a : T.laws.Axiom := ⟨2,.var 0,.var 1,h⟩
  refine ⟨[a], antisymm (T.fragment_below _) ?_⟩
  have k : (T.fragment [a]).variety ≤ (⊥ : Variety S) := by
    intro A ha
    apply (Variety.bot_mem A).mpr
    intro x y
    let ρ : Fin 2 → A := Fin.cases x (fun _ => y)
    have e := (EqTheory.fragment_le [a]).mp (refl (T.fragment [a])) a (by simp)
    exact @Models.holds S (T.fragment [a]).laws _ A.model.ops ha 2 (.var 0) (.var 1) e ρ
  have e := Variety.dual.mp k
  rwa [EqTheory.roundtrip] at e
