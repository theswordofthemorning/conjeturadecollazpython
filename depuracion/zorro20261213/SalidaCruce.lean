/- Control de desfases a la salida de la racha. -/
import CruceSiete
namespace SalidaCruce

-- Centro de la fase de −17 y número de pares ya usados.
def fase : Nat → Nat × Nat
  | 0 => (17,0)
  | n+1 =>
    let (g,p) := fase n
    if g%2=0 then (g/2,p+1) else ((3*g-1)/2,p)

-- El segundo centro es b/a con a impar. j es la diferencia de exponentes.
-- Si hay empate en j se exige que los centros difieran.
def pasos : Nat → Int → Int → Int → Int → Option Int
  | 0, _, _, _, j => if 0<j then some j else none
  | n+1, a, b, x, j =>
    if j=0 && b=a*x then none
    else pasos n a (if b%2=0 then b/2 else (3*b-a)/2) 1 (j+x%2-b%2)

def final (n : Nat) : Option Int :=
  let (g,p) := if n=0 then (1,4) else fase n
  let a : Int := 3^(p-3)
  pasos 30 a (a*g+3^(3-p)) 2 ((p:Int)-3)

def niveles : List Nat :=
  [29,9,8,10,7,11,5,11,6,12,12,12,8,12,10,15,10,29,15,21,16,17,17,23,16,19,16,16]

theorem periodo : fase 11=(17,4) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prefijo : (0 :: (List.range 27).map (·+6)).map final =
    niveles.map (fun j : Nat => some (j:Int)) := by decide +kernel

-- Denominador común 631^29 · (631^4 − 369^4).
def suma := (niveles.map (fun j => 369^j * 631^(29-j))).sum
theorem margen :
    5*(suma*(631^4-369^4) + 11*369^8*631^25) < 2*631^29*(631^4-369^4) := by
  decide +kernel

#print axioms periodo
#print axioms prefijo
#print axioms margen

open Salidas CruceSiete

-- En una ruta, tres relojes sobre seis trayectorias dejan sólo tres valores.
theorem salida {t d m a : Nat} (h : Ruta t d m) (ha : 6≤a) :
    iterar (d+a+1) (9*t+7)=iterar a (9*K m+7) ∧
    iterar (d+a+1) (81*t+64)=iterar (a+1) (9*L m+7) ∧
    iterar a (81*K m+64)=iterar (a+1) (81*L m+64) := by
  obtain ⟨p,q,r⟩ := sitios h
  have x := RelevoSiete.extender p (a-1)
  have y := RelevoSiete.extender q (a-4)
  have z := RelevoSiete.extender r (a-6)
  rw [show d+2+(a-1)=d+a+1 by omega,show 1+(a-1)=a by omega] at x
  rw [show d+5+(a-4)=d+a+1 by omega,show 5+(a-4)=a+1 by omega] at y
  rw [show 6+(a-6)=a by omega,show 7+(a-6)=a+1 by omega] at z
  exact ⟨x,y,z⟩

-- Las dos fases consecutivas que dan diferencias constantes 33 y 16.
theorem diferencias (x y : Nat) (hx : x+1=3*(y+1)) (hy : 17≤y) :
    fase 10=(34,3) ∧ fase 11=(17,4) ∧ (x+1-34)+33=x ∧ (y+1-17)+16=y :=
  ⟨by decide +kernel,periodo,by omega,by omega⟩

#print axioms salida
#print axioms diferencias
end SalidaCruce
