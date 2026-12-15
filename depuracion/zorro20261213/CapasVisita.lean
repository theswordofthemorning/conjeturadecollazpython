/- Gatas y Ratón. Un sitio nuevo con j≤i se alcanza por una de dos
   ramas. Una de ellas ya se había examinado en la fecha anterior. -/
import CapasDatos
namespace Franjas.Capas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Perfil where
  corto : Nat
  largo : Nat
  d : Nat
  filas : List Casilla

def tres : Perfil := ⟨1,3,4,filas1⟩
def quince : Perfil := ⟨5,15,8,filas5⟩

def corte (s t v : Nat) : Bool :=
  (t%3==2 && v≤750) ||
  (s==5 && ((t%27==20 && v≤843) || (t%81==20 && v≤1265)))

def cambio (d t a : Nat) := ((3^d+1)/2*(3^a*t+a))%3^d

def avanzaFila (P : Perfil) (w : Casilla) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := cambio P.d w.t a
  let r := mover z a w.r
  (Una.fuera w.z w.c a || tapa z c r || corte P.corto t r.2) ||
    (seguro P.largo (P.corto+1) P.d t r.1 a &&
      P.filas.any fun v => abarca v z c t r 0)

def verifica (P : Perfil) : Bool :=
  (P.d==4 || P.d==8) && 1≤P.corto && P.corto≤P.largo && P.largo≤21 &&
  (P.filas.any fun w => abarca w 2 4 (4537745%3^P.d) (1140,1141) 0) &&
  P.filas.all fun w => w.z≤4 && 0<w.c && avanzaFila P w 0 && avanzaFila P w 1

set_option maxHeartbeats 400000000 in
theorem tablas : verifica tres ∧ verifica quince := by decide +kernel
#print axioms tablas
