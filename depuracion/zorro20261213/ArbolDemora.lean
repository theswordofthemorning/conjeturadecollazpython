/- Rigidez de la demora mínima tras adelantar la visita de un paso. -/
import AdelantoCuatro
namespace Franjas.Cuarta
open Salidas Reinicios AlturaVecinas Capas Plazos
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def palabra : List Nat := [1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,0,1,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,0,0,1,1,0,1]

def pruebaUno (h t : Nat) (r : Banda) : Bool :=
  if 23<h then t%3!=2 || 751≤r.1
  else if h=23 then t%3==2 && r.2≤750 else true

def admite : Nat → Nat → Nat → Nat → Banda → List Nat → Bool → Bool
  | 0,_,c,_,_,_,bien => 0<c || bien
  | h+1,z,c,t,r,w,bien =>
    z≤4 && 0<c && [0,1].all fun a =>
      let j := indice z c a
      let d := distancia z c a
      let b := mover j a r
      let u := cambio 4 t a
      Una.fuera z c a || tapa j d b ||
        (Demora.franjas.any fun v => Demora.contiene v j d b (40-h)) ||
        admite h j d u b w.tail (bien && a==w.headD 2 && pruebaUno h u b)

set_option maxHeartbeats 500000000 in
theorem arbol : admite 41 0 11 47 (750,757) palabra true := by decide +kernel

#print axioms arbol

end Franjas.Cuarta
