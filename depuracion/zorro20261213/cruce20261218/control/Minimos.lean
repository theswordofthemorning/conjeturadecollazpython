import ReconoceClase

/- Control ejecutable. Se conservan las filas en el orden del producto. -/
open Futuro

def controlFuturo (n : ℕ) : IO Unit := do
  IO.println "x,M,r,N,lectura,encuentros,mayor,valores"
  for x in [1,2,3,7,27,212383] do
    for (m,r) in [(1,0),(1,1),(2,1),(9,7),(24,19),(589824,212383)] do
      let v := (List.range n).map (fun i => dato x (m*i+r))
      let total := lectura x m r n
      if total != v.sum then throw (IO.userError "suma")
      IO.println s!"{x},{m},{r},{n},{total},{(v.filter (·>0)).length},{v.foldl max 0},{String.intercalate " " (v.map toString)}"

#eval controlFuturo 128
