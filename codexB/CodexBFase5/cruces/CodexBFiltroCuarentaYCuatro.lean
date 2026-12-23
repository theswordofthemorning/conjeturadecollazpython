import CodexBUmbralDeVentanas
import CodexBCincoPuertas
import Lean.Elab.Tactic

/- Codex B · Separación de los dos conjuntos por doce tablas de bits.
   La generación de las tablas no interviene en la prueba de corrección.
   El núcleo comprueba ambos lados para las tablas que haya recibido. -/
namespace CodexBFiltroCuarentaYCuatro
open Salidas (T iterar)
open Reinicios (peso)
open Lean Elab Tactic
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option Elab.async false

def z : ℕ := 513801205
def marca (m x : ℕ) := 1 <<< ((x%4782969)%m)
def atras (m : ℕ) : ℕ → ℕ → ℕ
| 0,x => marca m x
| d+1,x => marca m x ||| atras m d (2*x) |||
    (if x%3=2 then atras m d ((2*x-1)/3) else 0)

def fabrica : List (ℕ × ℕ) := (List.range 12).map fun j=>
  let m := 16384-j
  let a := (List.range 17).foldl (fun u k=>u ||| marca m (iterar k z)) (atras m 27 z)
  (m,a)

def tablas : List (ℕ × ℕ) := by
  run_tac closeMainGoal `tablas (toExpr fabrica)

def indica (x : ℕ) := tablas.all (fun ma=>ma.2.testBit (x%ma.1))
def marcaR (x : ℕ) := indica (x%4782969)
def antes : ℕ → ℕ → Bool
| 0,x => marcaR x
| d+1,x => marcaR x && antes d (2*x) &&
    (x%3 != 2 || antes d ((2*x-1)/3))

def luego : ℕ → ℕ → Bool
| 0,x => marcaR x
| d+1,x => marcaR x && luego d (T x)

def descarta (r : ℕ) :=
  let g := iterar 16 r
  !marcaR g && (peso 16 r != 11 ||
    (!marcaR (g+1594323) && !marcaR (g+3188646)))

theorem inverso : antes 27 z=true := by decide +kernel
theorem directo : luego 16 z=true := by decide +kernel
theorem padres : QuinceMenos.pendientes.all descarta=true := by decide +kernel

end CodexBFiltroCuarentaYCuatro
#print axioms CodexBFiltroCuarentaYCuatro.inverso
#print axioms CodexBFiltroCuarentaYCuatro.directo
#print axioms CodexBFiltroCuarentaYCuatro.padres
