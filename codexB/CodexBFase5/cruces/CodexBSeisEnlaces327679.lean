import CodexBRadios327679
import CodexBHendidura44

/- Codex B · Una prueba de minimalidad completa para el índice
   cero del padre 327679, incluso con viajeros intermedios sin cota. -/
namespace CodexBSeisEnlaces327679
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanceDeUnRelevo (radio margen crece)
open CodexBCadenaDeRelevos (cadena arma)
open CodexBRadios327679
open CodexBFechaDelRelevo (separa)
open CodexBHendidura44 (base27)
attribute [local irreducible] Salidas.T iterar radio QuinceMenos.pendientes
variable {k n : ℕ}

theorem seis : cadena 45 6 327679 27 :=
  arma padre base27 ⟨4,1,rfl,122,by rw [r4];decide,64,by rw [r27];decide,llega⟩

theorem crece_hasta (l : k≤3) : radio 45 327679 k≤102 := by
  rw [←r3]
  exact (monotone_nat_of_le_succ (crece 45 327679)) l

theorem minimo (g : cadena 45 n 327679 27) : 6≤n := by
  by_contra! h
  cases n with
  | zero =>
    rw [cadena] at g
    omega
  | succ n =>
    obtain ⟨k,l,v,i,a,j,b,e⟩ := CodexBDistanciaDeLaRed.reduce g
    by_cases c : k≤3
    · have u := b.trans (margen 45 27 l).2
      exact separa corta (a.trans (crece_hasta c)) (by omega : j≤225) e
    rw [show k=4 by omega,r4] at a
    rw [show l=0 by omega,radio] at b
    exact separa larga a b e

end CodexBSeisEnlaces327679
#print axioms CodexBSeisEnlaces327679.seis
#print axioms CodexBSeisEnlaces327679.minimo
