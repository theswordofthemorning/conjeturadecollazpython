import CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte
import CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve

/- Codex B · R2137 · Avocetas. La progresión del padre 424603 tiene
un socio menor a las fechas veintitrés y cuarenta y dos para cada
índice. Todo reloj del socio paga al menos diecinueve pasos más
hasta esa fecha propia. Ninguna regla afín única sirve. -/
namespace CodexBAvocetasTresReglasYUnMismoParDeRelojes
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (antes)
open CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve (libre)
open CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte (base X ninguna reloj)

def semilla (r : ℕ) : ℕ :=
  if r=0 then 1230951181979 else if r=1 then 2696966685679 else 4162982189383

def Y (t : ℕ) := semilla (t%3)+2^42*(t/3)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem tabla {r : ℕ} (l : r<3) :
    0<semilla r ∧ semilla r<X r ∧ peso 42 (semilla r)=27 ∧ peso 23 (X r)=15 ∧
      iterar 42 (semilla r)=iterar 23 (X r) := by
  interval_cases r <;> decide +kernel

theorem paso (r q : ℕ) : X (r+3*q) = X r+modulo 23 12*q := by
  rw [X,X,modulo,modulo,show (3:ℕ)^12=3^11*3 by decide]
  ring

theorem fila {r : ℕ} (l : r<3) (q : ℕ) :
    let y := semilla r+2^42*q
    0<y ∧ y<X (r+3*q) ∧ iterar 42 y=iterar 23 (X (r+3*q)) := by
  obtain ⟨p,a,f,w,e⟩ := tabla l
  dsimp only
  rw [paso]
  refine ⟨by omega,Nat.add_lt_add_of_lt_of_le a
    (Nat.mul_le_mul_right q (by decide +kernel : 2^42≤modulo 23 12)),?_⟩
  rw [modulo,mul_assoc,(alzar ..).1,(alzar ..).1,e,f,w,←mul_assoc,←pow_add]

theorem todos (t : ℕ) :
    0<Y t ∧ Y t<X t ∧ iterar 42 (Y t)=iterar 23 (X t) := by
  have z := fila (Nat.mod_lt t (by decide : 0<3)) (t/3)
  rw [Nat.mod_add_div] at z
  exact z

theorem demora (t : ℕ) {d k : ℕ} (a : d≤23) (l : k≤d+18) :
    ¬Cita (X t) d k := by
  have v := libre (reloj.2.2.1.trans_le (Nat.le_add_right _ (modulo 23 11*t)))
    reloj.1 (ninguna t)
  exact antes (K:=18) v a l

theorem separa (t : ℕ) : Todos (X t) 23 11 ∧ ¬Unica (X t) 23 11 := by
  refine ⟨fun q=>?_,ninguna t⟩
  rw [X,add_assoc,←mul_add]
  exact ⟨42,23,le_rfl,42,le_rfl,Y (t+q),(todos (t+q)).2⟩

end CodexBAvocetasTresReglasYUnMismoParDeRelojes
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.tabla
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.paso
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.fila
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.todos
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.demora
#print axioms CodexBAvocetasTresReglasYUnMismoParDeRelojes.separa
