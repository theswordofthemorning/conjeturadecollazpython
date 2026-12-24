import CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte

/- Codex B · R1278 · Avocetas. Con la regla alternativa, los múltiplos de E por debajo de tres tableros se recuperan avanzando un paso par. Se añade una fecha al coste unitario. -/
namespace CodexBAvocetasLosMultiplosDelModuloInferior
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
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
open CodexBAvocetasCopiarLasMascaras (copia valido)
open CodexBAvocetasSeDuplicaLaFranja (Tramo todas unidad)
open CodexBAvocetasLaInduccionPorAlturas (Pares)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues Desplaza estable tres crece pares_d duplica)
open CodexBAvocetasMasAllaDelDobleEnDieciseisRondas (borde cubre)
open CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte (unidades caja)

theorem por_dos (v : x%2=0) (h : Final t (x/2)) : Final (t+1) x := by
  apply despues (h:=1)
  rwa [iterar,iterar,T,ite_eq_left v]

theorem mitad (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t) (a : 0<x) (b : x<4*2^d)
    (u : x%2=0) : Final (t+16*q+1) x := by
  apply por_dos u
  apply duplica f v p h
  · omega
  rw [pow_succ]
  omega

theorem amplia (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t) (a : 0<x) (b : x<4*2^d)
    (j : x%3≠0) (l : (2^d%3=1 ∧ x<3*2^d) ∨ 32*x<65*2^d) :
    Final (t+16*q+1) x := by
  by_cases u : x%2=0
  · exact mitad v f p h a b u
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7≤d)
  have g : x%2^s≠0 := by
    intro e
    have r : 2∣2^s := pow_one 2 ▸ pow_dvd_pow 2 (by omega : 1≤s)
    exact u (by rw [←Nat.mod_mod_of_dvd x r,e])
  rw [pow_add] at f h
  simp only [pow_add] at l
  have m : x<borde (2^s%81)*2^s := by
    rw [caja]
    change (128*2^s%3=1 ∧ x<3*(128*2^s)) ∨ 32*x<65*(128*2^s) at l
    split <;> omega
  have k : Tramo (Desplaza t) (128*2^s) 0 := h
  have e := unidades (P:=Desplaza t) (estable t q) f (tres t q) (crece t) k g m j
  rw [zero_add] at e
  exact sigue e

end CodexBAvocetasLosMultiplosDelModuloInferior
#print axioms CodexBAvocetasLosMultiplosDelModuloInferior.por_dos
#print axioms CodexBAvocetasLosMultiplosDelModuloInferior.mitad
#print axioms CodexBAvocetasLosMultiplosDelModuloInferior.amplia
