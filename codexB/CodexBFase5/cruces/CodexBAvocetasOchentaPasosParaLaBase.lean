import CodexBAvocetasLaInduccionPorAlturas

/- Codex B · R1169 · Avocetas. La pertenencia al ciclo uno dos al tiempo t es creciente. Los primeros doscientos cincuenta y cinco ya están dentro al tiempo ochenta. -/
namespace CodexBAvocetasOchentaPasosParaLaBase
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasSeDuplicaLaFranja (Tramo amplio)
open CodexBAvocetasLaInduccionPorAlturas (Pares tiempo duplica)

def Final (t n : ℕ) := iterar t n=1 ∨ iterar t n=2

theorem uno (n t : ℕ) : iterar (t+1) n=T (iterar t n) := by
  rw [sumar]
  rfl

theorem sigue (l : Final t n) : Final (t+1) n := by
  unfold Final at *
  rw [uno]
  rcases l with h|h
  · right;rw [h];rfl
  left;rw [h];rfl

theorem creciente : Crece Final := by
  intro t u n p h
  induction u, p using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact sigue ih

theorem pares (z : 1≤q) : Pares Final q := by
  intro t i v
  apply creciente (by omega : t+1≤t+16*q)
  unfold Final
  rw [add_comm,sumar,show iterar 1 (2*i)=i from doble i]
  exact v

set_option maxHeartbeats 2000000 in
theorem inicial : Tramo Final 256 80 := by
  have h : ∀i<256, 0 < i → iterar 80 i=1 ∨ iterar 80 i=2 := by decide +kernel
  exact fun i p l=>h i l p

theorem a_uno (v : Final t n) : ∃j≤t+1, iterar j n=1 := by
  rcases v with h|h
  · exact ⟨t,by omega,h⟩
  exact ⟨t+1,le_rfl,by rw [uno,h];rfl⟩

theorem contacto (v : Final t n) (h : Cita q m n) : Final (t+q) m := by
  obtain ⟨i,l,j,_,o⟩ := h
  have f : Final (j+t) n := creciente (by omega) v
  apply creciente (by omega : i+t≤t+q)
  unfold Final at *
  rwa [sumar, o,←sumar]

end CodexBAvocetasOchentaPasosParaLaBase
#print axioms CodexBAvocetasOchentaPasosParaLaBase.uno
#print axioms CodexBAvocetasOchentaPasosParaLaBase.sigue
#print axioms CodexBAvocetasOchentaPasosParaLaBase.creciente
#print axioms CodexBAvocetasOchentaPasosParaLaBase.pares
#print axioms CodexBAvocetasOchentaPasosParaLaBase.inicial
#print axioms CodexBAvocetasOchentaPasosParaLaBase.a_uno
#print axioms CodexBAvocetasOchentaPasosParaLaBase.contacto
