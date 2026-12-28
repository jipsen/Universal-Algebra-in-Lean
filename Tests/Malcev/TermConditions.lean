import UniversalAlgebra
open UniversalAlgebra UniversalAlgebra.Conditions UniversalAlgebra.Birkhoff
namespace Tests.TermConditions
inductive Sig : Nat → Type
  | vote : Sig 3
  | parity : Sig 3

abbrev ops : Ops Sig Bool where
  act f a := match f with
    | .vote => (a 0 && a 1) || (a 1 && a 2) || (a 0 && a 2)
    | .parity => (a 0 ^^ a 1) ^^ a 2
def B : Alg Sig := ⟨Bool,Free.raw ops⟩
def K : ClassOf Sig := fun D => D = B
abbrev T := Birkhoff.Id K
def app (s : Sig 3) (i j k : Three) : TermOn Sig Three :=
  .app s (Fin.cases (.var i) (Fin.cases (.var j) (fun _ => .var k)))
def term (s : Sig 3) := app s .x .y .z

theorem transfer {p q : TermOn Sig Three}
    (h : ∀ ρ : Three → Bool, @TermOn.eval Sig _ _ ops ρ p = @TermOn.eval Sig _ _ ops ρ q)
    {A : Type} (a : Model T A) (ρ : Three → A) : val a ρ p = val a ρ q := by
  apply Derives.sound (T := T) _ a ρ
  apply (kernel_iff K p q).mpr
  rintro D (rfl : D = B)
  exact h

theorem evalApp {A : Type} (a : Model T A) (s : Sig 3) (i j k : Three) (ρ : Three → A) :
      val a ρ (app s i j k) = val a (tri (ρ i) (ρ j) (ρ k)) (term s) := by
    apply congrArg (@Ops.act Sig _ a.ops 3 s)
    funext m
    match m with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

theorem vote : Majority T (term .vote) := by
  intro A a x y
  have h1 := transfer (p := app .vote .x .x .y) (q := .var .x)
    (by intro ρ; change ((ρ .x && ρ .x) || (ρ .x && ρ .y) || (ρ .x && ρ .y)) = ρ .x
        cases ρ Three.x <;> cases ρ Three.y <;> rfl) a (tri x y y)
  have h2 := transfer (p := app .vote .x .y .x) (q := .var .x)
    (by intro ρ; change ((ρ .x && ρ .y) || (ρ .y && ρ .x) || (ρ .x && ρ .x)) = ρ .x
        cases ρ Three.x <;> cases ρ Three.y <;> rfl) a (tri x y y)
  have h3 := transfer (p := app .vote .y .x .x) (q := .var .x)
    (by intro ρ; change ((ρ .y && ρ .x) || (ρ .x && ρ .x) || (ρ .y && ρ .x)) = ρ .x
        cases ρ Three.x <;> cases ρ Three.y <;> rfl) a (tri x y y)
  rw [evalApp] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem parity : Malcev T := by
  refine ⟨term .parity,?_⟩
  intro A a x y
  have h1 := transfer (p := app .parity .x .y .y) (q := .var .x)
    (by intro ρ; change ((ρ .x ^^ ρ .y) ^^ ρ .y) = ρ .x
        cases ρ Three.x <;> cases ρ Three.y <;> rfl) a (tri x y y)
  have h2 := transfer (p := app .parity .x .x .y) (q := .var .y)
    (by intro ρ; change ((ρ .x ^^ ρ .x) ^^ ρ .y) = ρ .y
        cases ρ Three.x <;> cases ρ Three.y <;> rfl) a (tri x y y)
  rw [evalApp] at h1 h2
  exact ⟨h1,h2⟩

example : CP T := malcev_iff.mpr parity
example : HMChain T 0 := (hagemann_mitschke 0).mp (cp_iff_two.mp (malcev_iff.mpr parity))
example : HMChain T 1 := by
  obtain ⟨p,h⟩ := parity
  refine ⟨fun i => if i = 0 then p else .var .z,fun {_} a x z => (h a x z).1,
    fun {_} _ _ _ => rfl,?_⟩
  intro i e A a x z
  have : i = 0 := by omega
  subst i
  exact (h a x z).2
example (h : HMChain T 1) : NPerm T 3 := (hagemann_mitschke 1).mpr h

example : Day T := day_of_cm (cm_of_cd (majority_cd vote))
example : CD T := cd_of_jonsson (jonsson_of_cd (majority_cd vote))
example : siPart (𝕍 K) = siPart (ℍ (𝕊 K)) := by
  apply si_hs
  · constructor
    · exact ⟨[B], fun _ e => List.mem_singleton.mpr e⟩
    · rintro D (rfl : D = B)
      refine ⟨[false,true],?_⟩
      change ∀ x : Bool, x ∈ [false,true]
      intro x; cases x <;> simp
  · rw [hsp,class_cd_iff]
    exact majority_cd vote
end Tests.TermConditions
