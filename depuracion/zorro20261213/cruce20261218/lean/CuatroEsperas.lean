import Lean
import Ocupacion

/-!
  Corrección a cuatro esperas en diferencia impar. Se trabaja primero
  con enteros con signo. El argumento a es 3^(k-1) para k impar.
  Para una diferencia par, hueco recibe 3^k y el desplazamiento.
  La unidad de J n es 1/2^(n+1). No hay muestreo de palabras.
-/
namespace TresPistas

def hueco (a d : ℤ) : ℕ :=
  if d%2 ≠ 0 then 0 else if d%4 ≠ 0 then 1 else if d%8 ≠ 0 then 2
  else if a%16=9 then 4 else if d%16 ≠ 0 then 3 else 5

def pasa (a d : ℤ) :=
  hueco a ((d-a)/2) + hueco (9*a) ((3*d+1)/2)

def J (a : ℤ) : ℕ → ℤ → ℕ
  | 0, d => if d%2=0 then 10 else pasa a d
  | n+1, d => if d%2=0 then J a n (d/2) + J a n ((3*d+1-3*a)/2)
              else 2^(n+1)*pasa a d

/-- Precio de pasar de una diferencia par a la próxima diferencia par,
    truncado el exceso de valoración que se paga por separado. -/
def paso (a d : ℤ) :=
  J a 4 ((d-3*a)/2) + J (9*a) 4 ((3*d+1)/2)

def casillas (x : ℕ) : ℕ → Bool
  | 0 => true
  | y+1 => decide (paso (8*(x:ℤ)+1) (2*(y:ℤ)+1) ≤ 150) && casillas x y

def filas : ℕ → Bool
  | 0 => true
  | x+1 => casillas x 512 && filas x

theorem unir {i : ℕ} (h : filas i=true) (g : casillas i 512=true) :
    filas (i+1)=true := by rw [filas,g,h]; rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/- Cada fila tiene su prueba por el núcleo para limitar la memoria máxima. -/
open Lean Elab Command in
run_cmd
  let mut ant ← `((rfl : filas 0=true))
  for i in [:128] do
    let y := Syntax.mkNumLit (toString i)
    let nom := mkIdent (.mkSimple s!"valida_{i}")
    elabCommand (← `(theorem $nom : casillas $y:num 512=true := by decide +kernel))
    ant ← `(unir $ant $nom)
  let todo := mkIdent `tabla
  elabCommand (← `(theorem $todo : filas 128=true := $ant))

#print axioms tabla
end TresPistas
