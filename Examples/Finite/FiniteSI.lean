import UniversalAlgebra.Finite.Compute
import UniversalAlgebra.Malcev.Day

namespace Examples.FiniteSI
open UniversalAlgebra UniversalAlgebra.Search UniversalAlgebra.Birkhoff UniversalAlgebra.Conditions

inductive Sig : Nat → Type
  | m : Sig 3
  | unary : Sig 1

def check : Checks Sig := symbols ⟨[⟨3,.m⟩,⟨1,.unary⟩],by rintro ⟨_,op⟩; cases op <;> simp⟩

abbrev ops (n : Nat) (g : Fin n → Fin n) : Ops Sig (Fin n) where
  act op a := match op with
    | .m => if a 1 = a 2 then a 1 else a 0
    | .unary => g (a 0)

def D (n : Nat) (g : Fin n → Fin n := id) : Table Sig :=
  ⟨⟨Fin n,Free.raw (ops n g)⟩,Enum.fin n,inferInstanceAs (DecidableEq (Fin n))⟩

def t (i j l : Three) : TermOn Sig Three :=
  .app .m (Fin.cases (.var i) (Fin.cases (.var j) (fun _ => .var l)))

def flip₂ (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0
def generators := [D 3,D 2 flip₂]
abbrev K := family generators
abbrev V := Variety.generate K

theorem holds {p q : TermOn Sig Three}
    (h : ∀ (n : Nat) (g : Fin n → Fin n) (ρ : Three → Fin n), @TermOn.eval Sig _ _ (ops n g) ρ p =
      @TermOn.eval Sig _ _ (ops n g) ρ q)
    {A : Type} (a : Model (Birkhoff.Id K) A) (ρ : Three → A) :
    val a ρ p = val a ρ q := by
  apply Derives.sound (T := Birkhoff.Id K) _ a ρ
  apply (kernel_iff K p q).mpr
  rintro _ ⟨E,k,rfl⟩
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · exact h 3 id
  · exact h 2 flip₂

theorem majority : Majority (Birkhoff.Id K) (t .x .y .z) := by
  intro A a x y
  have k (i j l : Three) (ρ : Three → A) :
      val a ρ (t i j l) = val a (tri (ρ i) (ρ j) (ρ l)) (t .x .y .z) := by
    apply congrArg (@Ops.act Sig _ a.ops 3 Sig.m)
    funext u
    match u with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have e := holds (p := t .x .x .y) (q := .var .x)
    (by intro n g ρ; change (if ρ .x = ρ .y then ρ .x else ρ .x) = ρ .x; simp) a (tri x y y)
  have g := holds (p := t .x .y .x) (q := .var .x)
    (by intro n g ρ; change (if ρ .y = ρ .x then ρ .y else ρ .x) = ρ .x; split <;> simp [*]) a (tri x y y)
  have l := holds (p := t .y .x .x) (q := .var .x)
    (by intro n g ρ; change (if ρ .x = ρ .x then ρ .x else ρ .y) = ρ .x; simp) a (tri x y y)
  rw [k] at e g l
  exact ⟨e,g,l⟩

theorem cd : ClassCD (𝕍 K) := by
  rw [hsp,class_cd_iff]
  exact majority_cd majority

def C : Catalogue V := certified check generators cd
def result := C.iso cd

/--
info: 8
-/
#guard_msgs in
#eval ((D 3).subalgebras check).length
/--
info: 2
-/
#guard_msgs in
#eval ((D 3).partitions check).length
/--
info: [3, 1]
-/
#guard_msgs in
#eval ((D 3).quotients check).map Table.size
/--
info: 6
-/
#guard_msgs in
#eval ((D 3).isos (D 3) check).items.length
def single : Catalogue (Variety.generate (family [D 3])) :=
  certified check [D 3] (fun A ha => cd A (monotone (K := family [D 3]) (L := K) (by
    rintro _ ⟨E,e,rfl⟩
    exact ⟨E,by rw [List.mem_singleton.mp e]; simp [generators],rfl⟩) ha))
/--
info: [[false, false], [true, false], [true, true]]
-/
#guard_msgs in
#eval single.masks check
/--
info: [2, 3, 2]
-/
#guard_msgs in
#eval C.reps.map Table.size
/--
info: [[true, true, false], [false, true, false], [false, false, true]]
-/
#guard_msgs in
#eval C.matrix check
/--
info: [[false, false, false],
 [false, false, true],
 [true, false, false],
 [true, false, true],
 [true, true, false],
 [true, true, true]]
-/
#guard_msgs in
#eval C.masks check
end Examples.FiniteSI
