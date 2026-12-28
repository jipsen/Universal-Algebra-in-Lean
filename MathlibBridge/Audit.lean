import Categories
import Bridge
open Equational.Horn.Mathlib
#print axioms theory_correct
#print axioms fo_roundtrip
#print axioms obj_roundtrip
#print axioms graph_roundtrip
#print axioms group_roundtrip
#print axioms ordered_roundtrip
#print axioms orderHom_roundtrip

example {V : Type} (G : SimpleGraph V) :
    let A := Equational.Horn.Graph.toObj (ofGraph G)
    letI := toFO A
    (foTheory Equational.Horn.Graph.theory).Model A :=
  (theory_correct _ _).mpr (Equational.Horn.Graph.models (ofGraph G))

#print axioms equivalence
#print axioms modelEquivalence
#print axioms universalTheory_correct
