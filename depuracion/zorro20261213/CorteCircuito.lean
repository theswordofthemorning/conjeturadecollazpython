/- Un solo objetivo por circuito, aun cuando los precios máximos
   sean distintos. Se permite cambiar el techo con cada nodo. -/
import FlechaLocal
namespace CorteCircuito
open Salidas PrimeraMarca FuenteTerminal EmparejarTecho EmparejarFuente
open MinimosTecho RecordFuente LimiteCadenas TechoTerminal
variable {x n s h M i Y : Nat}

theorem quitar (p : Nodo x) (f : Fuente n s) (v : Ruta (24*n+17) i x s) :
    x≤24*n+16 ∧ Primera (24*n+16) x n ∧ ¬Circuito (24*n+16) x := by
  obtain ⟨j,r⟩ := PrecioCircuito.volver f (M:=24*n+16) rfl v
  have b := NacimientoTecho.antes f
  have a := (valor f).2
  have w := (limites (recorrer r (Red.base (by omega) (by omega)))).2.1
  exact ⟨w,(exacta p w).mp ⟨by omega,j,s,r,f⟩⟩

theorem clasificar (p : Nodo x) (b : x≤M) (v : Primera M x n) (d : ¬Circuito M x)
    (g : Y<x) (h : Nat) :
    (∃ i, i<h ∧ x<iterar i x ∧ (iterar i x=36*n+26 ∨ iterar i x=108*n+80)) ∨
    Y<iterar h x ∨ ∃ k, Comun Y h x k := by
  rcases LimiteCadenas.clasificar p b d g h with ⟨k,t⟩|u
  · rw [DetectorTecho.unicoEvento v t.1]
    obtain ⟨i,a,w,e⟩ := alto t
    exact Or.inl ⟨i,a,by omega,e⟩
  exact Or.inr u

theorem circuito (p : Nodo x) (f : Fuente n s) (v : Ruta (24*n+17) i x s)
    (g : Y<x) (h : Nat) :
    (∃ j, j<h ∧ x<iterar j x ∧ (iterar j x=36*n+26 ∨ iterar j x=108*n+80)) ∨
    Y<iterar h x ∨ ∃ k, Comun Y h x k := by
  obtain ⟨b,z,u⟩ := quitar p f v
  exact clasificar p b z u g h

end CorteCircuito
#print axioms CorteCircuito.quitar
#print axioms CorteCircuito.clasificar
#print axioms CorteCircuito.circuito
