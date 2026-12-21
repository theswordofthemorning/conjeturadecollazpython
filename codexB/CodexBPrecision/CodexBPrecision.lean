import PrecioSigno
import ReservaSigno

/- Codex B · F4-240. En una inversión con l pasos, p ≤ l.
   Permite reutilizar el margen original por la segunda disyuntiva de
   PrecioSigno.retirar. También justifica saturar los pesos altos. -/

namespace CodexBPrecision
open Salidas Reinicios UnSigno PrecioSigno

theorem presupuesto {j l w p g : Nat} (hj : j ≤ 393)
    (hp : p ≤ l) (e : supera j l (w+g) p) :
    (p ≤ 21 → w < 256) ∧ (p ≤ 40 → w ≤ 262) := by
  unfold supera at e
  omega

theorem largo {l p : Nat} (e : 4961*l < 7863*p) :
    (p ≤ 15 → l ≤ 23) ∧ (p ≤ 16 → l ≤ 25) ∧ (p ≤ 21 → l ≤ 33) := by
  omega

theorem saturar {j l w y g : Nat} (hj : j ≤ 393) (hp : peso l y ≤ 21)
    (hw : 256 ≤ w) : ¬ supera j l (w+g) (peso l y) := by
  intro e
  have h := (presupuesto hj (ReservaSigno.longitud (ReservaSigno.inversa l y)) e).1 hp
  omega

variable {j l x y i : Nat}

theorem directa (hx : 65536 ≤ x) (hy : 0 < y) (hj : j ≤ 392) (hl : l ≤ 393)
    (h : iterar l y = iterar j x) (hp : peso l y ≤ 40)
    (e : supera j l (peso j x) (peso l y)) : socio x := by
  have hw := (presupuesto (w:=peso j x) (g:=0) (by omega : j ≤ 393)
    (ReservaSigno.longitud (ReservaSigno.inversa l y)) e).2 hp
  exact PrecioSigno.directa hx hy hj hl h (Or.inr hw) e

theorem impar (hx : 65536 ≤ x) (hy : 0 < y) (hj : j ≤ 392) (hl : l ≤ 393)
    (hm : iterar j x%2=1) (h : iterar l y=3*iterar j x+1)
    (hp : peso l y ≤ 40)
    (e : supera j l (peso j x+1) (peso l y)) : socio x := by
  have hw := (presupuesto (by omega : j ≤ 393)
    (ReservaSigno.longitud (ReservaSigno.inversa l y)) e).2 hp
  apply PrecioSigno.por_tres hx hy hj hl (by omega) (Or.inr hw) e
  exact ⟨j+1,l+1,by rw [sumar,sumar l 1,h]; exact (uno_siguiente hm).2.1.symm⟩

theorem salida_cero (hx : 65536 ≤ x) (hy : 0 < y) (hj : j ≤ 392) (hl : l ≤ 393)
    (hm : iterar j x%2=1) (h : iterar l y=(iterar j x-1)/2)
    (hp : peso l y ≤ 40)
    (s : signo (T (iterar j x)) i 0)
    (e : supera (j+1) l (peso j x) (peso l y)) : socio x := by
  have hw := (presupuesto (w:=peso j x) (g:=0) (by omega : j+1 ≤ 393)
    (ReservaSigno.longitud (ReservaSigno.inversa l y)) e).2 hp
  apply PrecioSigno.retirar (j:=j) (e:=1) (a:=0) (g:=0) hx hy hj hl (by decide)
    (Or.inr hw) _ e
  · refine ⟨(j+1)+(i+1),l+(i+1),?_⟩
    rw [sumar (j+1),sumar j 1,sumar l (i+1),h,←(uno_siguiente hm).2.2.1]
    exact (coincide s).symm
  rw [h]
  simp [B]
  omega

theorem salida_uno (hx : 65536 ≤ x) (hy : 0 < y) (hj : j ≤ 392) (hl : l ≤ 393)
    (hm : iterar j x%2=1) (h : iterar l y=3*iterar j x+2)
    (hp : peso l y ≤ 40)
    (s : signo (T (iterar j x)) i 1)
    (e : supera j l (peso j x+1) (peso l y)) : socio x := by
  have hw := (presupuesto (by omega : j ≤ 393)
    (ReservaSigno.longitud (ReservaSigno.inversa l y)) e).2 hp
  apply PrecioSigno.por_tres hx hy hj hl (by omega) (Or.inr hw) e
  refine ⟨(j+1)+(i+1),(l+1)+(i+1),?_⟩
  rw [sumar (j+1),sumar j 1,sumar (l+1) (i+1),sumar l 1,h]
  have a:=(coincide s).symm
  change _ = iterar _ (derecha (T _)) at a
  rw [(uno_siguiente hm).2.2.2] at a
  exact a

#print axioms presupuesto
#print axioms largo
#print axioms saturar
#print axioms directa
#print axioms impar
#print axioms salida_cero
#print axioms salida_uno
end CodexBPrecision
