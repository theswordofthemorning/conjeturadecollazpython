import DosPar
import Lean

/- La tabla se usa como fuente de candidatos. El núcleo comprueba las
   familias y la igualdad de la lista de restos con la de fase 3. -/
namespace DosPar
open QuinceMenos

def padre (n : Nat) := n%1048576
def bits (n : Nat) := n/1048576%64
def base (n : Nat) := n/67108864%16384
def plazo (n : Nat) := n/1099511627776%128
def amigo (n : Nat) := n/140737488355328

def fila (n : Nat) :=
  decide (bits n ≤ 56 ∧ base n < 2^bits n ∧ plazo n ≤ 67) &&
    prueba (inicio (padre n) (base n)) (amigo n) (16+bits n) (plazo n)

theorem junta {a b : List Nat} (h : a.all fila=true) (g : b.all fila=true) :
    (a++b).all fila=true := by rw [List.all_append,h,g];rfl

def Panel := ∃ ls : List Nat, ls.map padre=pendientes ∧ ls.all fila=true

set_option maxRecDepth 90000
set_option maxHeartbeats 18000000

open Lean Elab Command in
run_cmd
  let localizacion := ((System.FilePath.mk (← getFileName)).parent.getD ".")
  let texto ← IO.FS.readFile (localizacion / ".." / "evidencia" / "doble.csv")
  let mut datos : Std.HashMap Nat Nat := {}
  for linea in (texto.splitOn "\n").drop 1 do
    unless linea.isEmpty do
      let fila := (linea.splitOn ",").map String.toNat!
      let r := fila[0]!
      let b := fila[3]! - 16
      let n := (((fila[11]!*128+fila[7]!)*16384+fila[9]!)*64+b)*1048576+r
      datos := datos.insert r n
  let restos := QuinceMenos.pendientes
  let tam := 128
  let mut todos ← `(([] : List Nat))
  let mut prueba ← `((rfl : ([] : List Nat).all fila = true))
  let cantidad := (restos.length + tam - 1) / tam
  for paso in [:cantidad] do
    let i := cantidad - 1 - paso
    let ns := (((restos.drop (i*tam)).take tam).map fun r =>
      Syntax.mkNumLit (toString (datos.getD r 0))).toArray
    let ls := mkIdent (.mkSimple s!"sitios_{i}")
    let ok := mkIdent (.mkSimple s!"pasaron_{i}")
    elabCommand (← `(def $ls : List Nat := [$[$ns:num],*]))
    elabCommand (← `(theorem $ok : List.all $ls fila = true := by decide +kernel))
    todos ← `($ls ++ $todos)
    prueba ← `(junta $ok $prueba)
  let todo := mkIdent `panel
  elabCommand (← `(theorem $todo : Panel := by
    refine ⟨$todos,?_, $prueba⟩
    decide +kernel))

#print axioms panel
end DosPar
