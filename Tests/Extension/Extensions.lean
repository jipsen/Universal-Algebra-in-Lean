import UniversalAlgebra
import Tests.Horn.Horn

namespace Tests.Extensions
open UniversalAlgebra UniversalAlgebra.Horn
universe u
variable {X : Type u}
example [R : ResiduatedLattice X] :
    @ResiduatedLattice.Hom X _ R (MacNeille.completion (orderedReduct X)) :=
  MacNeille.embedding X
example (P : ResiduatedPomonoid X) (a : MacNeille.Cut P) :
    CompleteOrder.iSup (fun x : {x // a.val.mem x} => MacNeille.eta P x.val) = a :=
  MacNeille.joinDense P a
example (P : ResiduatedPomonoid X) :
    (ResFrame.orderFrame P).nucleus = MacNeille.closure P := rfl
example (B : Bounded X) (x y : X) :
    Bounded.sigma (fun t : Fin 2 → X => B.join (t 0) (t 1))
      (B.eta ∘ fun i => if i = 0 then x else y) = CompleteOrder.join (B.eta x) (B.eta y) :=
  (Bounded.extends_op (B := B) _ (fun i : Fin 2 => if i = 0 then x else y)).1.trans (B.join_eta x y)
example (K : ClassOf.{0,0,0} Graph.sig) : 𝕍 K = ModAt (At K) := atomic_hsp.{0,0,0} K
open UniversalAlgebra.Horn.Finite
def two := readTable Tests.Horn.graph 1 #[] #[#[false,true,true,false]]
def looped := readTable Tests.Horn.graph 1 #[] #[#[true,true,true,false]]
example : (spec Graph.laws Graph.denials).Models two.obj :=
  @of_decide_eq_true _ (modelTest two Graph.laws Graph.denials) rfl
example : ¬ (spec Graph.laws Graph.denials).Models looped.obj :=
  @of_decide_eq_false _ (modelTest looped Graph.laws Graph.denials) rfl
end Tests.Extensions
