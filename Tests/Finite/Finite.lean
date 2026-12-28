import UniversalAlgebra
namespace Tests.Finite
open UniversalAlgebra UniversalAlgebra.Search UniversalAlgebra.Birkhoff
def emptySig : Nat → Type := fun _ => Empty
def checks : Checks emptySig := symbols ⟨[],by rintro ⟨i,h⟩; cases h⟩
def plain (n : Nat) : Table emptySig :=
  ⟨⟨Fin n,Free.raw ⟨fun {_} op _ => nomatch op⟩⟩,Enum.fin n,inferInstanceAs (DecidableEq (Fin n))⟩

inductive Pointed : Nat → Type | zero : Pointed 0
def ptCheck : Checks Pointed := symbols ⟨[⟨0,.zero⟩],by rintro ⟨_,f⟩; cases f; simp⟩
def pointed : Table Pointed :=
  ⟨⟨Bool,Free.raw ⟨fun {_} _ _ => false⟩⟩,Enum.bool,inferInstanceAs (DecidableEq Bool)⟩

/-- info: [false, false, true, false] -/
#guard_msgs in
#eval [0,1,2,3].map fun n => (plain n).isSI checks
/-- info: [1, 0, 1] -/
#guard_msgs in
#eval [((plain 0).homs (plain 0) checks).items.length,
       ((plain 1).homs (plain 0) checks).items.length,
       ((plain 0).homs (plain 1) checks).items.length]
/-- info: 2 -/
#guard_msgs in
#eval (pointed.domains ptCheck).items.length
/-- info: 5 -/
#guard_msgs in
#eval ((plain 3).partitions checks).length
/-- info: [true, false] -/
#guard_msgs in
#eval [(plain 2).leHS (plain 3) checks,(plain 3).leHS (plain 2) checks]

universe u
variable {S : Nat → Type u} {V : Variety S} (C : Catalogue V) (c : Checks S)
example (cd : ClassCD V.members) (W : Subvariety V) :
    W ∈ (C.varieties c cd).items := (C.varieties c cd).covers W
example (cd : ClassCD V.members) (D : C.Down) :
    C.encode (C.decode D) = D := C.encode_decode cd D
end Tests.Finite
