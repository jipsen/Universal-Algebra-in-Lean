import UniversalAlgebra.Universal
import Tests.Horn.Horn

namespace Tests.Universal
open UniversalAlgebra UniversalAlgebra.Horn UniversalAlgebra.Horn.Finite
universe u

universal class Mixed (A : Type u) where
  r : A → A → Prop
  noLoop (x : A) : r x x → False
  connected (x y : A) : x = y ∨ r x y ∨ r y x
  step (x y z : A) : r x y → r y z → x = z ∨ r x z

class Pick (A : Type u) where
  op : A → A → A
  pick (x y : A) : op x y = x ∨ op x y = y
derive_universal Pick

example (p : Pick Bool) : Pick.ofObj p.toObj (Pick.models p) = p := Pick.roundtrip p

def emptyGraph : Table Graph.sig :=
  tab (m := 0) (fun x => nomatch x.2.1) (fun _ => false)
def graphTable (b : Bool) : Table Graph.sig :=
  ⟨(if b then Tests.Horn.complete else Tests.Horn.discrete).toObj,
    Search.Enum.bool,inferInstanceAs (DecidableEq Bool),by
      intro n p t
      cases p
      cases b
      · exact isFalse id
      · exact inferInstanceAs (Decidable (t 0 ≠ t 1))⟩

-- This bijection preserves edges but fails to reflect them.
#guard @decide _ (injectiveTest (graphTable false) (graphTable true) Tests.Horn.inclusion)
#guard @decide _ (surjectiveTest (graphTable false) (graphTable true) Tests.Horn.inclusion)
#guard !(@decide _ (strongTest (graphTable false) (graphTable true) Tests.Horn.graph Tests.Horn.inclusion))
#guard !(@decide _ (embeddingTest (graphTable false) (graphTable true) Tests.Horn.graph Tests.Horn.inclusion))
#guard !(@decide _ (isomorphismTest (graphTable false) (graphTable true) Tests.Horn.graph Tests.Horn.inclusion))
#guard @decide _ (isomorphismTest emptyGraph emptyGraph Tests.Horn.graph (Hom.identity _))
#guard @decide _ (embedTest emptyGraph (graphTable true) Tests.Horn.graph)
#guard !(@decide _ (isoTest emptyGraph (graphTable true) Tests.Horn.graph))

def inside (D : Table Graph.sig) (ds : List (Table Graph.sig)) :=
  @decide _ (membership D Tests.Horn.graph ds)
#guard inside emptyGraph [graphTable true]
#guard !inside emptyGraph []
#guard inside (graphTable false) [graphTable false]
#guard !inside (graphTable false) [graphTable true]
#guard !inside (graphTable true) [graphTable false]
#guard inside (graphTable true) [graphTable false,graphTable true]

def test (D : Table Graph.sig) (n : Nat) :=
  @decide _ (universalTest D ⟨n,[],[]⟩)
#guard !test emptyGraph 0
#guard test emptyGraph 1
#guard !test (graphTable true) 1

def atMostOne : UniversalClause Graph.sig := ⟨2,[],[.eq (.var 0) (.var 1)]⟩
#guard !(@decide _ (theoryTest (graphTable false) [atMostOne]))
#guard @decide _ (theoryTest emptyGraph [atMostOne])

example (L : Signature.{0,0}) (K : ClassOf.{0,0,0} L) :
    𝕌 K = UC.Models (UC.Laws K) := UC.generated.{0,0,0} K
example (L : Signature.{0,0}) :
    CompleteOrder.DuallyAlgebraic.{_,0} (UC.UniversalClass.{0,0,0} L) :=
  UC.dually_algebraic.{0,0,0} L
end Tests.Universal
