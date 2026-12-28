import Tests.Horn.Horn
import UniversalAlgebra.Finite.HornExport
open UniversalAlgebra.Horn UniversalAlgebra.Horn.Finite

def main (args : List String) : IO Unit := do
  match args with
  | [dir] =>
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir ++ "/graphs.json")
      (exportTheory Tests.Horn.graph Graph.laws Graph.denials).pretty
    IO.FS.writeFile (dir ++ "/pomonoids.json")
      (exportTheory Tests.Horn.pom Pomonoid.laws Pomonoid.denials).pretty
  | _ => throw (IO.userError "supply one output directory")
