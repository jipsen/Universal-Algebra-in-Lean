import Examples.Finite.FiniteSI
open UniversalAlgebra.Search Examples.FiniteSI

def main : IO Unit := do
  let A := D 3
  IO.println s!"Closed subsets (empty included): {(A.subalgebras check).length}"
  IO.println s!"Congruences: {(A.partitions check).length}"
  IO.println s!"Quotient sizes up to isomorphism: {(A.quotients check).map Table.size}"
  IO.println s!"Automorphisms: {(A.isos A check).items.length}"
  IO.println s!"One generator, downsets: {single.masks check}"
  IO.println s!"Two generators, SI sizes: {C.reps.map Table.size}"
  IO.println "HS order, row below column"
  for row in C.matrix check do IO.println s!"  {row}"
  IO.println "Subvarieties encoded by SI membership"
  for row in C.masks check do IO.println s!"  {row}"
