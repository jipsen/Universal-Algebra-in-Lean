import UniversalAlgebra
open UniversalAlgebra UniversalAlgebra.Birkhoff UniversalAlgebra.CompleteOrder
universe u
variable {S : Nat → Type u} (K : ClassOf S) (V W : Variety S)
example : 𝕍 K = ℍ (𝕊 (ℙ K)) := rfl
example : 𝕍 (𝕍 K) = 𝕍 K := idempotent K
example : 𝕍 K = Mod (Birkhoff.Id K) := hsp K
example : V ⊓ W ≤ V := (le_meet.mp (refl (V ⊓ W))).1
example : V ≤ V ⊔ W := (join_le.mp (refl (V ⊔ W))).1
example : V ≤ W ↔ W.fcon ≤ V.fcon := Variety.fcon_dual
example : (⊤ : Variety S).fcon = ⊥ := Variety.top_fcon
example : iSup (fun _ : Empty => V) = ⊥ :=
  antisymm (iSup_le fun i => nomatch i) (bot_le _)
example : iInf (fun _ : Empty => V) = ⊤ :=
  antisymm (le_top _) (le_iInf fun i => nomatch i)
example (θ : FCon S) (h : θ.r (.var 0) (.var 1)) : θ = ⊤ := by
  apply antisymm (le_top _)
  intro p q _
  exact FCon.invariant θ (fun i => if i = 0 then p else q) h
example (θ : FCon S) : θ.variety.fcon = θ := FCon.variety_roundtrip θ
example (x y : Term S 0) (θ : FCon S) :
    θ.theory.laws 0 x y ↔ θ.r (x.instantiate Fin.elim0) (y.instantiate Fin.elim0) := by
  constructor
  · exact fun h => h Fin.elim0
  · intro h σ
    have e : σ = Fin.elim0 := funext fun i => nomatch i
    rwa [e]
