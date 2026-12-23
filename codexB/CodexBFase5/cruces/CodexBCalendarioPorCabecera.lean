import CodexBTresFechasSinCima

/- Codex B · R222. Al pedir dos impares en la fecha 16, la
   cabecera binaria del padre conoce TODAS las fechas de cima
   anteriores. Las cinco copias ternarias coinciden. -/
namespace CodexBCalendarioPorCabecera
open Salidas (iterar T sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBCalendarioDeCimas (Cima)
open CodexBTresFechasSinCima
open CodexBCincoCopias (bits marca)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w i n r : ℕ}
set_option maxHeartbeats 1900000

def predice (x i : ℕ) : Bool :=
  if i=0 then false else if i=1 then decide (Penultima (T x))
  else if i<12 then decide (Cima (iterar i x))
  else if i=12 then decide (FinDeCorte (iterar i x))
  else false

def plan (x : ℕ) := bits ((List.range 16).filter (predice x))
def real (x : ℕ) := bits ((List.range 16).filter (fun i=>decide (Cima (iterar i x))))

theorem centro (p : x%4=3) (a : 2 ≤ i) (b : i≤11) :
    Cima (iterar i x) ↔ Cima (iterar i (x%65536)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  have t := Nat.pow_dvd_pow 2 (by omega : j≤9)
  have e : 288*2^j∣147456 := Nat.mul_dvd_mul_left 288 t
  rw [sumar,sumar]
  exact CodexBCalendarioDeCimas.fecha ((paso_dos p).of_dvd e)

theorem doce (p : x%4=3) (e : iterar 16 x%4=3) :
    Cima (iterar 12 x) ↔ FinDeCorte (iterar 12 (x%65536)) := by
  have w : iterar 4 (iterar 12 x)%4=3 := by rwa [←sumar]
  have m : iterar 12 x≡iterar 12 (x%65536) [MOD 144] := by
    rw [show 12=2+10 by decide,sumar,sumar]
    exact pasa (paso_dos p)
  rw [ultima w]
  unfold Nat.ModEq at m
  unfold FinDeCorte CodexBInicioDeUnaSubida.Entra CodexBAntesDeDosImpares.indice
  omega

theorem instante (p : viajero x) (e : iterar 16 x%4=3) (l : i<16) :
    predice (x%65536) i=true ↔ Cima (iterar i x) := by
  have q := (CodexBDosHuecosDeTritos.restos p).1
  rw [predice]
  by_cases h : i=0
  · rw [h,ite_eq_left rfl,iterar]
    have t := (CodexBTodoPadreEsValle.abierto p).1.1
    simp [Cima,CodexBVallesYAltos.Alto,t]
  rw [ite_eq_right h]
  by_cases a : i=1
  · rw [a,ite_eq_left rfl,decide_eq_true_eq,iterar,iterar,en_uno q]
    have z := pasa (i:=1) (n:=32)
      ((show x%65536≡x [MOD 65536] from Nat.mod_modEq _ _).of_dvd (by decide))
    rw [iterar,iterar,iterar,iterar] at z
    unfold Penultima
    rw [show T (x%65536)%32=T x%32 from z]
  rw [ite_eq_right a]
  by_cases k : i<12
  · rw [ite_eq_left k,decide_eq_true_eq]
    exact (centro q (by omega) (by omega)).symm
  rw [ite_eq_right k]
  by_cases u : i=12
  · rw [u,ite_eq_left rfl,decide_eq_true_eq];exact (doce q e).symm
  rw [ite_eq_right u]
  have f : ¬Cima (iterar i x) := tres (i:=16-i) (by omega) (by omega) (by
    rw [←sumar,show i+(16-i)=16 by omega];exact e)
  simp [f]

theorem exacto (p : viajero x) (e : iterar 16 x%4=3) : real x=plan (x%65536) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [real,plan,marca,marca,List.mem_filter,List.mem_filter,decide_eq_true_eq]
  exact and_congr_right fun t=>(instante p e (List.mem_range.mp t)).symm

theorem prueba (i x : ℕ) : (real x).testBit i=true ↔ i<16 ∧ Cima (iterar i x) := by
  rw [real,marca,List.mem_filter,List.mem_range,decide_eq_true_eq]

end CodexBCalendarioPorCabecera
#print axioms CodexBCalendarioPorCabecera.centro
#print axioms CodexBCalendarioPorCabecera.doce
#print axioms CodexBCalendarioPorCabecera.instante
#print axioms CodexBCalendarioPorCabecera.exacto
#print axioms CodexBCalendarioPorCabecera.prueba
