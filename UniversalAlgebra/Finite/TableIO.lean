import UniversalAlgebra.Finite.Fast
import Lean.Data.Json
namespace UniversalAlgebra.Search.Table
open Lean
universe u
variable {S : Nat → Type u}

/-- Supply a name for each operation to be exported. -/
def toJSON (D : Table S) (names : List (String × (Σ n, S n))) : Json :=
  Json.mkObj [("size",toJson D.size),("operations",Json.arr (names.map fun (name,i) =>
    Json.mkObj [("symbol",toJson name),("arity",toJson i.1),("values",toJson (D.values i.2))]).toArray)]

def writeJSON (path : System.FilePath) (ds : List (Table S))
    (names : List (String × (Σ n, S n))) : IO Unit :=
  IO.FS.writeFile path (Json.arr (ds.map fun d => d.toJSON names).toArray).compress
end UniversalAlgebra.Search.Table
