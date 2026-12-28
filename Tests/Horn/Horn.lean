import UniversalAlgebra.Horn.Finite
import UniversalAlgebra.Horn.Representation

namespace Tests.Horn
open UniversalAlgebra UniversalAlgebra.Horn UniversalAlgebra.Horn.Finite

def graph : Alphabet Graph.sig where
  funcs := ⟨[],by rintro ⟨_,f⟩; cases f⟩
  rels := ⟨[⟨2,.adj⟩],by rintro ⟨_,r⟩; cases r; simp⟩
  feq := by intro n x; cases x
  req := by intro n x; cases x; intro y; cases y; exact isTrue rfl

def graphs (n : Nat) := models graph n Graph.laws Graph.denials
#guard (graphs 3).length == 8
#guard (unique graph (graphs 3)).length == 4
#guard (graphs 0).length == 1

def pom : Alphabet Pomonoid.sig where
  funcs := ⟨[⟨0,.unit⟩,⟨2,.mul⟩],by rintro ⟨_,f⟩; cases f <;> simp⟩
  rels := ⟨[⟨2,.le⟩],by rintro ⟨_,r⟩; cases r; simp⟩
  feq := by intro n x; cases x <;> intro y <;> cases y <;> exact isTrue rfl
  req := by intro n x; cases x; intro y; cases y; exact isTrue rfl

def poms (n : Nat) := models pom n Pomonoid.laws Pomonoid.denials
#guard (poms 2).length == 8
#guard (unique pom (poms 2)).length == 4
#guard (poms 0).isEmpty

abbrev discrete : Graph Bool := ⟨fun _ _ => False,fun _ _ => id,fun _ => id⟩
abbrev complete : Graph Bool := ⟨(· ≠ ·),fun _ _ h => Ne.symm h,fun _ h => h rfl⟩
def inclusion : Hom discrete.toObj complete.toObj where
  toFun := id
  map_op := by intro n op; cases op
  preserve := by intro n p; cases p; exact fun _ h => h.elim

example : inclusion.Onto ∧ ¬ inclusion.Embeds := by
  refine ⟨fun y => ⟨y,rfl⟩,fun h => ?_⟩
  exact h.2 .adj (fun i => decide (i.val = 0)) (by change true ≠ false; decide)
end Tests.Horn
