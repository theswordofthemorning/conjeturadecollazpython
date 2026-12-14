/- Aplicaciones al período mínimo. Sólo se pide que los valores
   de la vuelta sean distintos, sin hipótesis sobre el mínimo. -/
import MitadEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {b n x i j : ℕ} {S : Finset Parte}

theorem anterior_distinto (hc : CicloPropio n x) (hij : i<j) (hj : j<n) :
    iterar i x ≠ iterar j x := by
  have hr := hc.rotacion (show 0<j-i by omega) (by omega)
  have hh := (girar_sin_tope hr i).1.distinta
  rw [←sumar,Nat.sub_add_cancel hij.le] at hh
  exact hh

theorem distintos_vuelta (hc : CicloPropio n x) : Distintos x n := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (anterior_distinto hc h (mem_range.mp hj) he).elim
  · exact h
  · exact (anterior_distinto hc h (mem_range.mp hi) he.symm).elim

theorem abierta (hd : Distintos x n) (hl : Lectura x n S) : Abierta x S := by
  intro p hp hh he
  have hv := hl.palabras p hp
  have := hv.fin
  have := hv.positivo
  have hj : p.a=p.a+p.h :=
    hd (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he
  omega

theorem mitad_vuelta (hc : CicloPropio n x) (hx : x<2^b) (hl : Lectura x n S)
    (hm : (S.card:ℝ)≤2*masa b n) (hr : masa b n≤2*∑ p ∈ S, solape b p) :
    697/1000*masa b n-4 ≤ impares x b n := by
  have hd := distintos_vuelta hc
  have hb : 0<b := by
    by_contra! hu
    rw [show b=0 by omega,pow_zero] at hx
    exact (Nat.not_lt_of_ge hc.positivo) hx
  exact mitad hb hc.positivo hx hd hl (abierta hd hl) hm hr

theorem posicion_vuelta (hc : CicloPropio n x) (hl : Lectura x n S) :
    (2+beta)*cuadrados S + 2*(1+beta)^2*reloj x n ≤
      (1+beta)*n*(2*z x 0+n+(1+beta)) :=
  vuelta hc.vuelta hl (abierta (distintos_vuelta hc) hl)

#check posicion_vuelta
#print axioms anterior_distinto
#print axioms distintos_vuelta
#print axioms abierta
#print axioms mitad_vuelta
#print axioms posicion_vuelta
end Camaleonas.Entradas
